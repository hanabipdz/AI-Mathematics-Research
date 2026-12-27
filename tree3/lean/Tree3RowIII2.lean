import Tree3III2Canonical

/-! The final tight row: III-2. The exceptional seven-vertex tree is
precharged once, leaving the [0,1] fork layers and one chain of cost 5. -/
namespace WeakTree3
namespace Mixed

def OptCost : Option Item → Nat
  | none => 0
  | some x => x.cost

def OptLe : Option Item → Option Item → Prop
  | none,none => True
  | some x,some y => x.le y
  | _,_ => False

def OptFits : Nat → List (Option Item) → Prop
  | _,[] => True
  | t,x::xs => OptCost x≤t ∧ OptFits (t+1) xs

def OptBad (xs : List (Option Item)) : Prop := xs.Pairwise (fun x y => ¬ OptLe x y)

def strip : List (Option Item) → List Item
  | [] => []
  | none::xs => strip xs
  | some x::xs => x::strip xs

def skipped : List (Option Item) → Nat
  | [] => 0
  | none::xs => 1+skipped xs
  | some _::xs => skipped xs

theorem strip_length (xs : List (Option Item)) : (strip xs).length+skipped xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [strip,skipped] <;> omega

theorem mem_strip {x : Item} {xs : List (Option Item)} : x ∈ strip xs ↔ some x ∈ xs := by
  induction xs with
  | nil => simp [strip]
  | cons y ys ih => cases y <;> simp [strip,ih]

theorem skipped_eq_zero {xs : List (Option Item)} (h : none ∉ xs) : skipped xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact False.elim (h (by simp))
    | some x => exact ih (fun hn => h (by simp [hn]))

theorem skipped_le_one {xs : List (Option Item)} (hb : OptBad xs) : skipped xs≤1 := by
  induction xs with
  | nil => simp [skipped]
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp hb
    cases x with
    | none =>
      have hn : none ∉ xs := fun h => hh.1 none h trivial
      simp [skipped,skipped_eq_zero hn]
    | some x => exact ih hh.2

theorem strip_fits {xs : List (Option Item)} {t : Nat} (hf : OptFits t xs) :
    Fits (t+skipped xs) (strip xs) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    change OptCost x≤t ∧ OptFits (t+1) xs at hf
    have ht := ih hf.2
    cases x with
    | none =>
      simp only [strip,skipped]
      exact fits_mono (by omega) ht
    | some x =>
      simp only [strip,skipped,Fits]
      have hx : x.cost≤t := hf.1
      exact ⟨by omega,fits_mono (by omega) ht⟩

theorem strip_bad {xs : List (Option Item)} (hb : OptBad xs) : Bad (strip xs) := by
  induction xs with
  | nil => simp [strip,Bad]
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp hb
    cases x with
    | none => exact ih hh.2
    | some x =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih hh.2⟩
      intro y hy hle
      exact hh.1 (some y) (mem_strip.mp hy) hle

theorem optFits_ofFn {n t : Nat} (p : Fin n → Option Item)
    (hf : ∀ i, OptCost (p i)≤t+i.val) : OptFits t (List.ofFn p) := by
  induction n generalizing t with
  | zero => simp [OptFits]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨?_,?_⟩
    · simpa using hf 0
    · apply ih
      intro i
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hf i.succ

-- A useful general result: at most one exceptional term may be removed
-- before entering any ordinary certificate run, even if no exception occurs.
theorem one_exception_run (mins chains : List Nat) (t : Nat)
    (xs : List (Option Item)) (hf : OptFits t xs) (hb : OptBad xs)
    (hall : ∀ x, some x ∈ xs → x.Allowed mins (initial mins chains)) :
    ∃ s v, Run mins (initial mins chains) (t+1) s v ∧ t+xs.length≤v := by
  have hfit : Fits (t+1) (strip xs) := fits_mono (by have := skipped_le_one hb; omega) (strip_fits hf)
  have ha : ∀ x ∈ strip xs, x.Allowed mins (initial mins chains) := fun x hx => hall x (mem_strip.mp hx)
  obtain ⟨s,v,hr,hv⟩ := simulate mins (initial mins chains) (t+1) (strip xs)
    (initial mins chains) (t+1) Run.start hfit (strip_bad hb) ha
  have hlen := strip_length xs
  have hs := skipped_le_one hb
  exact ⟨s,v,hr,by omega⟩

end Mixed
namespace RootedTree

-- None is the unique seven-point exception. Some fork is a path or
-- ordinary fork; some chain has fixed minimum 5 and c=j+1 side vertices.
def III2Rep (T : RootedTree) : Option Mixed.Item → Prop
  | none => T.Exceptional
  | some (.fork p) => T.Represents p ∧ p.h≤1
  | some (.chain d j) => d=5 ∧ T.n=5+j ∧
    Embeds T (Double.tree 1 1 (j+1)) ∧ Embeds (Double.tree 1 1 (j+1)) T

theorem III2_rep_exists (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hd : ¬ Embeds (Double.tree 2 1 1) T) : ∃ p, T.III2Rep p := by
  rcases III2_classification T hs hf hd with ⟨p,hp,hh⟩|⟨c,hc,hn,h₁,h₂⟩|he
  · exact ⟨some (.fork p),hp,hh⟩
  · have he : c-1+1=c := by omega
    refine ⟨some (.chain 5 (c-1)),rfl,by omega,?_⟩
    simpa [he] using And.intro h₁ h₂
  · exact ⟨none,he⟩

theorem III2_rep_cost {T : RootedTree} {p : Option Mixed.Item} (hp : T.III2Rep p) :
    Mixed.OptCost p≤T.n := by
  cases p with
  | none => exact Nat.zero_le _
  | some p =>
    cases p with
    | fork q => exact le_of_eq hp.1.2.1
    | chain d j =>
      change d+j≤T.n
      rcases hp with ⟨rfl,hn,_,_⟩
      omega

theorem III2_rep_le {S T : RootedTree} {p q : Option Mixed.Item}
    (hp : S.III2Rep p) (hq : T.III2Rep q) (hle : Mixed.OptLe p q) : Embeds S T := by
  cases p with
  | none =>
    cases q with
    | none => exact exceptional_embeds hp hq
    | some q => exact False.elim hle
  | some p =>
    cases q with
    | none => exact False.elim hle
    | some q =>
      cases p with
      | fork a =>
        cases q with
        | fork b =>
          exact embeds_trans hp.1.2.2.1 (embeds_trans (ForkCode.le_embeds hp.1.1 hq.1.1 hle) hq.1.2.2.2)
        | chain d j => exact False.elim hle
      | chain d j =>
        cases q with
        | fork b => exact False.elim hle
        | chain e k =>
          have hh : j≤k := hle.2
          exact embeds_trans hp.2.2.1 (embeds_trans (Double.double_embedding (a:=1) (b:=1) (A:=1) (B:=1) (by omega : 1≤1) (by omega : 1≤1) (by omega : j+1≤k+1)) hq.2.2.2)

theorem III2_rep_allowed {T : RootedTree} {p : Mixed.Item} (hp : T.III2Rep (some p)) :
    p.Allowed [0,1] (initial [0,1] [5]) := by
  cases p with
  | chain d j =>
    have he : d=5 := hp.1
    subst d; simp [Mixed.Item.Allowed,initial]
  | fork q =>
    have hh : q.h≤1 := hp.2
    have ha : q.b≤q.a := hp.1.1.1
    have hb : q.b=0 → q.h=0 := hp.1.1.2
    unfold Mixed.Item.Allowed ForkCode.Allowed initial
    have hq2 : q.h = 0 ∨ q.h = 1 := by omega
    refine ⟨by simp; omega,?_,ha,?_⟩
    · rcases hq2 with h|h
      · simp [h]
      · simp [h]
        have hbne : q.b ≠ 0 := by intro h0; have := hb h0; omega
        omega
    · intro c hc
      rcases hq2 with h|h <;> simp [h, initial] at hc

end RootedTree

-- Produce the actual row-cover witness, not merely an inequality.
theorem rowIII2_suffix_run {n : Nat} (seq : Fin n → RootedTree) (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 2 1 1).tree (seq i))
    (hd : ∀ i, ¬ Embeds (Double.tree 2 1 1) (seq i)) :
    ∃ s v, Run [0,1] (initial [0,1] [5]) 8 s v ∧ 7+n≤v := by
  classical
  have hr : ∀ i : Fin n, ∃ p, (seq i).III2Rep p :=
    fun i => (seq i).III2_rep_exists (hs i) (hf i) (hd i)
  choose p hp using hr
  let xs := List.ofFn p
  have hfit : Mixed.OptFits 7 xs := by
    apply Mixed.optFits_ofFn
    intro i
    exact le_trans (RootedTree.III2_rep_cost (hp i)) (hb.1 i)
  have hbad : Mixed.OptBad xs := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    exact hb.2 i j hij (RootedTree.III2_rep_le (hp i) (hp j) hle)
  have hall' : ∀ y ∈ xs, ∀ x, y=some x → x.Allowed [0,1] (initial [0,1] [5]) := by
    change ∀ y ∈ List.ofFn p, ∀ x, y=some x → x.Allowed [0,1] (initial [0,1] [5])
    rw [List.forall_mem_ofFn_iff]
    intro i x he
    have h := hp i
    rw [he] at h
    exact RootedTree.III2_rep_allowed h
  have hall : ∀ x, some x ∈ xs → x.Allowed [0,1] (initial [0,1] [5]) :=
    fun x hx => hall' (some x) hx x rfl
  obtain ⟨s,v,hr,hv⟩ := Mixed.one_exception_run [0,1] [5] 7 xs hfit hbad hall
  have hlen : xs.length=n := by simp [xs]
  exact ⟨s,v,hr,by omega⟩

theorem rowIII2_suffix_bound {n : Nat} (seq : Fin n → RootedTree) (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 2 1 1).tree (seq i))
    (hd : ∀ i, ¬ Embeds (Double.tree 2 1 1) (seq i)) : 3+n≤844424930131960 := by
  obtain ⟨s,v,hr,hv⟩ := rowIII2_suffix_run seq hb hs hf hd
  have hh := row_III_2_bound hr
  omega

theorem rowIII2_prefix_bound {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3 ≤ len)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hf : Embeds (seq ⟨1,by omega⟩) (Shape.fork 2 1 1).tree)
    (hd : Embeds (seq ⟨2,by omega⟩) (Double.tree 2 1 1)) : len ≤ 844424930131960 := by
  let f : Fin (len-3) → Fin len := fun i => ⟨i.val+3,by have hi := i.isLt; omega⟩
  let tail : Fin (len-3) → RootedTree := seq ∘ f
  have htail : BudgetBad 7 tail := by
    constructor
    · intro i
      have hi := hb.1 (f i)
      change (seq (f i)).n ≤ 7 + i.val
      change (seq (f i)).n ≤ i.val + 3 + 4 at hi
      omega
    · intro i j hij
      exact hb.2 (f i) (f j) (by change i.val+3 < j.val+3; have hi : i.val < j.val := hij; omega)
  have hstar : ∀ i, ¬ Embeds Shape.star3.tree (tail i) := by
    intro i hi
    exact hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+3; omega) (embeds_trans hs hi)
  have hfork : ∀ i, ¬ Embeds (Shape.fork 2 1 1).tree (tail i) := by
    intro i hi
    exact hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+3; omega) (embeds_trans hf hi)
  have hdouble : ∀ i, ¬ Embeds (Double.tree 2 1 1) (tail i) := by
    intro i hi
    exact hb.2 ⟨2,by omega⟩ (f i) (by change 2 < i.val+3; omega) (embeds_trans hd hi)
  have h := rowIII2_suffix_bound tail htail hstar hfork hdouble
  omega

end WeakTree3
