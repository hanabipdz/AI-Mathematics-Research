import Tree3III1Canonical

/-! Mixed tuple/chain simulation for all numerical rows. Chain labels are
minimum vertex costs, distinct in the original table. Removing a label uses
its current slot in the certificate, not its original position. -/
namespace WeakTree3
namespace Mixed

inductive Item where
  | fork (p : ForkCode)
  | chain (d j : Nat)
  deriving DecidableEq, Repr

namespace Item

def cost : Item → Nat
  | .fork p => p.cost
  | .chain d j => d+j

def le : Item → Item → Prop
  | .fork p, .fork q => p.le q
  | .chain d j, .chain e k => d=e ∧ j≤k
  | _, _ => False

theorem refl (x : Item) : x.le x := by
  cases x with
  | fork p => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | chain d j => exact ⟨rfl,le_rfl⟩

def Allowed (mins : List Nat) (s : State) : Item → Prop
  | .fork p => ForkCode.Allowed mins s p
  | .chain d _ => d ∈ s.chains

def cut : Item → Item → Bool
  | .fork p, .fork q => ForkCode.cut p q
  | .chain d _, .chain e _ => decide (d=e)
  | _, _ => false

end Item

def Fits : Nat → List Item → Prop
  | _, [] => True
  | t, x::xs => x.cost ≤ t ∧ Fits (t+1) xs

def Bad (xs : List Item) : Prop := xs.Pairwise (fun x y => ¬ x.le y)

theorem fits_mono {t u : Nat} {xs : List Item} (htu : t≤u) (h : Fits t xs) : Fits u xs := by
  induction xs generalizing t u with
  | nil => trivial
  | cons x xs ih =>
    change x.cost≤t ∧ Fits (t+1) xs at h
    exact ⟨le_trans h.1 htu,ih (by omega) h.2⟩

theorem bad_nodup {xs : List Item} (h : Bad xs) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hx => hh.1 x hx x.refl,ih hh.2⟩

def erased (x : Item) (xs : List Item) := xs.filter (x.cut)
def kept (x : Item) (xs : List Item) := xs.filter (fun y => !(x.cut y))

theorem partition_length (x : Item) (xs : List Item) :
    (erased x xs).length+(kept x xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases h : x.cut y <;> simp [erased,kept,List.filter,h] at ih ⊢ <;> omega

theorem fits_kept (x : Item) (xs : List Item) (t : Nat) (h : Fits t xs) :
    Fits (t+(erased x xs).length) (kept x xs) := by
  induction xs generalizing t with
  | nil => trivial
  | cons y ys ih =>
    change y.cost≤t ∧ Fits (t+1) ys at h
    have ht := ih (t+1) h.2
    cases hc : x.cut y
    · simp [erased,kept,List.filter,hc,Fits] at ht ⊢
      exact ⟨by omega,fits_mono (by omega) ht⟩
    · simp [erased,kept,List.filter,hc] at ht ⊢
      exact fits_mono (by omega) ht

-- A general cardinality lemma. The bounding space may itself have duplicates.
theorem length_le_of_mem {xs ys : List Item} (hn : xs.Nodup)
    (hm : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  have hs : xs.toFinset ⊆ ys.toFinset := by
    intro x hx
    simp only [List.mem_toFinset] at hx ⊢
    exact hm x hx
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn] at hc
  exact le_trans hc (List.toFinset_card_le ys)

-- Every deleted fork is counted in the existing finite fork bounding space.
theorem fork_erased_mem {mins : List Nat} {s : State} {p : ForkCode} {t : Nat}
    {xs : List Item} (hp : p.cost≤t) (hb : Bad (.fork p::xs))
    (hall : ∀ y ∈ xs, y.Allowed mins s) {y : Item} (hy : y ∈ erased (.fork p) xs) :
    y ∈ (ForkCode.removedSpace mins s p (t-(1+p.h+p.b))).map Item.fork := by
  have hm := List.mem_filter.mp (show y ∈ xs.filter (Item.cut (.fork p)) from hy)
  cases y with
  | chain d j => simp [Item.cut] at hm
  | fork q =>
    have hbad : ¬ p.le q := (List.pairwise_cons.mp hb).1 (.fork q) hm.1
    have hpair : ForkCode.TupleBad [p,q] := by
      unfold ForkCode.TupleBad
      simp [hbad]
    have hq : ForkCode.Allowed mins s q := hall (.fork q) hm.1
    have hmem : q ∈ ForkCode.erased p [q] := by
      have hc : ForkCode.cut p q = true := hm.2
      simp [ForkCode.erased,hc]
    have hspace := ForkCode.erased_mem_space hp hpair (by simpa using hq) hmem
    exact List.mem_map.mpr ⟨q,hspace,rfl⟩

theorem fork_charge {mins : List Nat} {s : State} {p : ForkCode} {t : Nat}
    {xs : List Item} (hp : p.cost≤t) (hb : Bad (.fork p::xs))
    (hall : ∀ y ∈ xs, y.Allowed mins s) :
    t+1+(erased (.fork p) xs).length ≤ after mins s t (.fork p.h p.b) := by
  have hn : (erased (.fork p) xs).Nodup := (bad_nodup (List.pairwise_cons.mp hb).2).filter _
  have hc := length_le_of_mem hn (fun y hy => fork_erased_mem hp hb hall hy)
  simp only [List.length_map] at hc
  have he := ForkCode.removedSpace_length mins s p t
  omega

-- An independent chain contributes at most its pivot parameter plus one.
theorem chain_charge {d j t : Nat} {xs : List Item}
    (hf : d+j≤t) (hb : Bad (.chain d j::xs)) :
    t+1+(erased (.chain d j) xs).length ≤ 2*t-d+1 := by
  have hn : (erased (.chain d j) xs).Nodup := (bad_nodup (List.pairwise_cons.mp hb).2).filter _
  have hm : ∀ y ∈ erased (.chain d j) xs, y ∈ (List.range j).map (Item.chain d) := by
    intro y hy
    have hh := List.mem_filter.mp (show y ∈ xs.filter (Item.cut (.chain d j)) from hy)
    cases y with
    | fork q => simp [Item.cut] at hh
    | chain e k =>
      have he : d=e := by simpa [Item.cut] using hh.2
      subst e
      have hbad := (List.pairwise_cons.mp hb).1 (.chain d k) hh.1
      have hk : k<j := by simpa [Item.le] using hbad
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩
  have hc := length_le_of_mem hn hm
  simp only [List.length_map,List.length_range] at hc
  omega

-- Select an occurrence of a chain label and expose the exact before/after
-- list decomposition. Equal numerical minima can be merged as a relaxation
-- only if the represented comparison really is an embedding.
theorem slot {d : Nat} {cs : List Nat} (hd : d ∈ cs) :
    ∃ l r : List Nat, cs=l++d::r := by
  induction cs with
  | nil => simp at hd
  | cons a cs ih =>
    rcases List.mem_cons.mp hd with h|h
    · subst a; exact ⟨[],cs,rfl⟩
    · obtain ⟨l,r,he⟩ := ih h
      exact ⟨a::l,r,by simp [he]⟩

theorem slot_lookup (l r : List Nat) (d : Nat) :
    (l++d::r).getD l.length 0=d := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [List.getD] using ih

theorem slot_remove (l r : List Nat) (d : Nat) :
    (l++d::r).take l.length ++ (l++d::r).drop (l.length+1)=l++r := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [List.take,List.drop] using congrArg (List.cons a) ih

theorem slot_move (mins : List Nat) (s : State) (t d : Nat) (l r : List Nat)
    (he : s.chains=l++d::r) (hd : d≤t) :
    Move.chain l.length ∈ moves mins s t := by
  apply List.mem_append.mpr; left
  unfold chainMoves
  apply List.mem_map.mpr
  refine ⟨l.length,List.mem_filter.mpr ⟨List.mem_range.mpr ?_,?_⟩,rfl⟩
  · rw [he]; simp
  · rw [he,slot_lookup]; exact decide_eq_true hd

theorem slot_after (mins : List Nat) (s : State) (t d : Nat) (l r : List Nat)
    (he : s.chains=l++d::r) : after mins s t (.chain l.length)=2*t-d+1 := by
  simp only [after,he,slot_lookup]

theorem slot_dest (mins : List Nat) (s : State) (d : Nat) (l r : List Nat)
    (he : s.chains=l++d::r) : (dest mins s (.chain l.length)).chains=l++r := by
  simp only [dest,he,slot_remove]

theorem fork_allowed_kept {mins : List Nat} {s : State} {p : ForkCode} {y : Item}
    (h : y.Allowed mins s) (hc : Item.cut (.fork p) y=false) :
    y.Allowed mins (dest mins s (.fork p.h p.b)) := by
  cases y with
  | fork q => exact ForkCode.allowed_kept h hc
  | chain d j => exact h

theorem chain_allowed_kept {mins : List Nat} {s : State} {d j : Nat} {l r : List Nat}
    (he : s.chains=l++d::r) {y : Item} (h : y.Allowed mins s)
    (hc : Item.cut (.chain d j) y=false) :
    y.Allowed mins (dest mins s (.chain l.length)) := by
  cases y with
  | fork q => exact h
  | chain e k =>
    have hne : d≠e := by simpa [Item.cut] using hc
    change e ∈ (dest mins s (.chain l.length)).chains
    rw [slot_dest mins s d l r he]
    change e ∈ s.chains at h
    rw [he] at h
    simpa [List.mem_append,List.mem_cons,Ne.symm hne] using h

-- One shared simulation lemma, including arbitrary interleavings of
-- forks and independent chains. The prefix is an arbitrary existing run.
private theorem simulate_aux (mins : List Nat) (s0 : State) (t0 : Nat) :
    ∀ n : Nat, ∀ (xs : List Item) (s : State) (t : Nat),
      xs.length≤n → Run mins s0 t0 s t → Fits t xs → Bad xs →
      (∀ y ∈ xs, y.Allowed mins s) →
      ∃ sf v, Run mins s0 t0 sf v ∧ t+xs.length≤v := by
  intro n
  induction n with
  | zero =>
    intro xs s t hn hr hf hb hall
    cases xs with
    | nil => exact ⟨s,t,hr,by simp⟩
    | cons x xs => simp at hn
  | succ n ih =>
    intro xs s t hn hr hf hb hall
    cases xs with
    | nil => exact ⟨s,t,hr,by simp⟩
    | cons x xs =>
      change x.cost≤t ∧ Fits (t+1) xs at hf
      have hx := hall x (by simp)
      have htail : ∀ y ∈ xs, y.Allowed mins s := fun y hy => hall y (by simp [hy])
      -- Pick a certificate move that precharges all erased items.
      have hstep : ∃ m : Move, m ∈ moves mins s t ∧
          t+1+(erased x xs).length≤after mins s t m ∧
          (∀ y, y.Allowed mins s → x.cut y=false → y.Allowed mins (dest mins s m)) := by
        cases x with
        | fork p =>
          exact ⟨.fork p.h p.b,ForkCode.allowed_move hx hf.1,
            fork_charge hf.1 hb htail,fun y hy hc => fork_allowed_kept hy hc⟩
        | chain d j =>
          obtain ⟨l,r,he⟩ := slot hx
          refine ⟨.chain l.length,slot_move mins s t d l r he (by have hfit : d+j≤t := hf.1; omega),?_,?_⟩
          · rw [slot_after mins s t d l r he]; exact chain_charge hf.1 hb
          · intro y hy hc; exact chain_allowed_kept he hy hc
      obtain ⟨m,hm,hc,ha⟩ := hstep
      let u := after mins s t m
      let sf := dest mins s m
      have hr' : Run mins s0 t0 sf u := Run.step hr m hm u le_rfl
      have hf' : Fits u (kept x xs) := fits_mono hc (fits_kept x xs (t+1) hf.2)
      have hb' : Bad (kept x xs) := (List.pairwise_cons.mp hb).2.sublist (by apply List.filter_sublist)
      have hall' : ∀ y ∈ kept x xs, y.Allowed mins sf := by
        intro y hy
        have hh := List.mem_filter.mp (show y ∈ xs.filter (fun y => !(x.cut y)) from hy)
        have hcut : x.cut y=false := by simpa using hh.2
        exact ha y (htail y hh.1) hcut
      have hlen := partition_length x xs
      have hn' : (kept x xs).length≤n := by simp at hn; omega
      obtain ⟨sf',v,hv,hbound⟩ := ih (kept x xs) sf u hn' hr' hf' hb' hall'
      refine ⟨sf',v,hv,?_⟩
      change u+(kept x xs).length≤v at hbound
      change t+1+(erased x xs).length≤u at hc
      simp only [List.length_cons]
      omega

theorem simulate (mins : List Nat) (s0 : State) (t0 : Nat)
    (xs : List Item) (s : State) (t : Nat) (hr : Run mins s0 t0 s t)
    (hf : Fits t xs) (hb : Bad xs) (hall : ∀ y ∈ xs, y.Allowed mins s) :
    ∃ sf v, Run mins s0 t0 sf v ∧ t+xs.length≤v :=
  simulate_aux mins s0 t0 xs.length xs s t le_rfl hr hf hb hall

theorem fits_ofFn {n t : Nat} (p : Fin n → Item)
    (h : ∀ i, (p i).cost≤t+i.val) : Fits t (List.ofFn p) := by
  induction n generalizing t with
  | zero => simp [Fits]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨?_,?_⟩
    · simpa using h 0
    · apply ih
      intro i
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h i.succ

theorem certificate_bound (mins chains : List Nat) (t B : Nat) (cert : List Entry)
    (hc : closed mins cert B=true) (hi : covers cert (initial mins chains) t=true)
    (xs : List Item) (hf : Fits t xs) (hb : Bad xs)
    (hall : ∀ x ∈ xs, x.Allowed mins (initial mins chains)) : t+xs.length≤B := by
  obtain ⟨s,v,hr,hv⟩ := simulate mins (initial mins chains) t xs (initial mins chains) t Run.start hf hb hall
  exact le_trans hv (run_bound mins cert B hc hi hr)

end Mixed
end WeakTree3
