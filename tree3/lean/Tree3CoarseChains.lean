import Tree3RowII5

/-! V8: chain-count relaxation. Labels need not equal the true minimum
size of their chains. Charge a uniform extra budget K to accommodate them.
All results are candidate Lean proofs pending local compilation. -/
namespace WeakTree3

-- For a run with no fork layers, the potential (t+1)*2^(number of
-- chains) never increases. The +1 also permits a chain label of zero.
theorem chain_run_potential {s0 s : State} {t0 t : Nat}
    (hr : Run [] s0 t0 s t) :
    (t+1)*2^s.chains.length ≤ (t0+1)*2^s0.chains.length := by
  induction hr with
  | start => exact le_rfl
  | @step s t prev m hm v hv ih =>
    cases m with
    | fork h b => simp [moves,chainMoves] at hm
    | chain i =>
      have hi : i < s.chains.length := by
        simp only [moves,List.length_nil,List.range_zero,List.flatMap_nil,List.append_nil,
          chainMoves,List.mem_map] at hm
        obtain ⟨j,hj,he⟩ := hm
        have hj' := (List.mem_filter.mp hj).1
        have he' : j=i := by injection he
        simpa [he'] using List.mem_range.mp hj'
      have hlen : (dest [] s (.chain i)).chains.length+1=s.chains.length := by
        simp only [dest,List.length_append,List.length_take,List.length_drop]
        rw [min_eq_left (Nat.le_of_lt hi)]
        omega
      have hv' : v+1≤2*(t+1) := by simp only [after] at hv; omega
      calc
        (v+1)*2^(dest [] s (.chain i)).chains.length ≤
            (2*(t+1))*2^(dest [] s (.chain i)).chains.length := Nat.mul_le_mul_right _ hv'
        _ = (t+1)*2^s.chains.length := by
            rw [← hlen,pow_succ]; ring
        _ ≤ _ := ih

namespace ForkCode

-- A finite partition of the represented tuple order into K chains.
-- A label is merely an identifier; level is bounded by actual cost.
theorem chain_partition_bound_shift (ps : List ForkCode) (t K D : Nat)
    (hf : Fits t ps) (hb : TupleBad ps)
    (label level : ForkCode → Nat)
    (hlabel : ∀ p ∈ ps, label p < K)
    (hlevel : ∀ p ∈ ps, label p+level p ≤ p.cost+D)
    (hreflect : ∀ p ∈ ps, ∀ q ∈ ps,
      label p=label q → level p≤level q → p.le q) :
    t+ps.length ≤ (t+D+1)*2^K := by
  let enc : ForkCode → Mixed.Item := fun p => .chain (label p) (level p)
  let xs := ps.map enc
  have hfit : Mixed.Fits (t+D) xs := by
    have aux : ∀ (qs : List ForkCode) (u : Nat), Fits u qs →
        (∀ p ∈ qs, label p<K ∧ label p+level p≤p.cost+D) → Mixed.Fits (u+D) (qs.map enc) := by
      intro qs
      induction qs with
      | nil => simp [Mixed.Fits]
      | cons p qs ih =>
        intro u h ha
        change p.cost≤u ∧ Fits (u+1) qs at h
        have hp := ha p (by simp)
        have ht := ih (u+1) h.2 (fun q hq => ha q (by simp [hq]))
        change label p+level p≤u+D ∧ Mixed.Fits (u+D+1) (qs.map enc)
        exact ⟨by omega,by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht⟩
    exact aux ps t hf (fun p hp => ⟨hlabel p hp,hlevel p hp⟩)
  have hbad : Mixed.Bad xs := by
    unfold xs Mixed.Bad
    apply List.pairwise_map.mpr
    have aux : ∀ qs : List ForkCode, TupleBad qs →
        (∀ p ∈ qs, ∀ q ∈ qs, label p=label q → level p≤level q → p.le q) →
        qs.Pairwise (fun p q => ¬ (enc p).le (enc q)) := by
      intro qs
      induction qs with
      | nil => simp
      | cons p qs ih =>
        intro h hr
        have h' := List.pairwise_cons.mp h
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih h'.2 (fun a ha b hh => hr a (by simp [ha]) b (by simp [hh]))⟩
        intro q hq he
        change label p=label q ∧ level p≤level q at he
        exact h'.1 q hq (hr p (by simp) q (by simp [hq]) he.1 he.2)
    exact aux ps hb hreflect
  let st := initial [] (List.range K)
  have hall : ∀ x ∈ xs, x.Allowed [] st := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    change label p ∈ List.range K
    exact List.mem_range.mpr (hlabel p hp)
  obtain ⟨s,v,hr,hv⟩ := Mixed.simulate [] st (t+D) xs st (t+D) Run.start hfit hbad hall
  have hpot := chain_run_potential hr
  have hv' : v+1≤(v+1)*2^s.chains.length := by
    have hp : 1 ≤ (2:Nat)^s.chains.length := by
      have hpos : 0 < (2:Nat)^s.chains.length := Nat.pow_pos (by decide : 0 < 2)
      omega
    simpa using Nat.mul_le_mul_left (v+1) hp
  have hst : st.chains.length=K := by simp [st,initial]
  have hlen : xs.length=ps.length := by simp [xs]
  rw [hst] at hpot
  omega

theorem chain_partition_bound (ps : List ForkCode) (t K : Nat)
    (hf : Fits t ps) (hb : TupleBad ps)
    (label level : ForkCode → Nat)
    (hlabel : ∀ p ∈ ps, label p < K)
    (hlevel : ∀ p ∈ ps, level p ≤ p.cost)
    (hreflect : ∀ p ∈ ps, ∀ q ∈ ps,
      label p=label q → level p≤level q → p.le q) :
    t+ps.length ≤ (t+K+1)*2^K := by
  apply chain_partition_bound_shift ps t K K hf hb label level hlabel
  · intro p hp
    have h₁ := hlabel p hp
    have h₂ := hlevel p hp
    omega
  · exact hreflect

-- Useful list-to-list interface for actual rooted-tree suffixes.
theorem list_representation {n t : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad t seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hq : ∀ i, ¬ Embeds Shape.q.tree (seq i))
    (legal : ForkCode → Prop)
    (hr : ∀ i p, (seq i).Represents p → legal p) :
    ∃ ps : List ForkCode, ps.length=n ∧ Fits t ps ∧ TupleBad ps ∧
      (∀ p ∈ ps, p.genuine ∧ legal p) := by
  classical
  have hex : ∀ i, ∃ p, (seq i).Represents p := fun i =>
    (seq i).forbidden_star_q_representation (hs i) (hq i)
  choose p hp using hex
  let ps := List.ofFn p
  have hfit : Fits t ps := by
    have aux : ∀ {k : Nat} (f : Fin k → ForkCode) (u : Nat),
        (∀ i, (f i).cost≤u+i.val) → Fits u (List.ofFn f) := by
      intro k
      induction k with
      | zero => intro f u h; simp [Fits]
      | succ k ih =>
        intro f u h
        rw [List.ofFn_succ]
        refine ⟨by simpa using h 0,?_⟩
        apply ih
        intro i
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h i.succ
    apply aux
    intro i
    rw [(hp i).2.1]
    exact hb.1 i
  have hbad : TupleBad ps := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    have he := le_embeds (hp i).1 (hp j).1 hle
    exact hb.2 i j hij (embeds_trans (hp i).2.2.1 (embeds_trans he (hp j).2.2.2))
  refine ⟨ps,by simp [ps],hfit,hbad,?_⟩
  change ∀ x ∈ List.ofFn p, x.genuine ∧ legal x
  rw [List.forall_mem_ofFn_iff]
  intro i
  exact ⟨(hp i).1,hr i (p i) (hp i)⟩

-- Split at the first point satisfying a decidable predicate. This is
-- an order-preserving decomposition, not a rearrangement of the bad list.
theorem first_split (P : ForkCode → Prop) [DecidablePred P] (ps : List ForkCode) :
    (∀ p ∈ ps, ¬ P p) ∨
    ∃ pre p post, ps=pre++p::post ∧ (∀ q ∈ pre, ¬ P q) ∧ P p := by
  induction ps with
  | nil => left; simp
  | cons p ps ih =>
    by_cases hp : P p
    · right; exact ⟨[],p,ps,rfl,by simp,hp⟩
    · rcases ih with h|⟨pre,q,post,he,hpre,hq⟩
      · left; intro q hq; rcases List.mem_cons.mp hq with rfl|hm
        · exact hp
        · exact h q hm
      · right; refine ⟨p::pre,q,post,by simp [he],?_,hq⟩
        intro a ha; rcases List.mem_cons.mp ha with rfl|hm
        · exact hp
        · exact hpre a hm

theorem fits_append {pre post : List ForkCode} {t : Nat} (hf : Fits t (pre++post)) :
    Fits t pre ∧ Fits (t+pre.length) post := by
  induction pre generalizing t with
  | nil => simpa [Fits] using hf
  | cons p pre ih =>
    change p.cost≤t ∧ Fits (t+1) (pre++post) at hf
    have h := ih hf.2
    refine ⟨⟨hf.1,h.1⟩,?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.2

end ForkCode
end WeakTree3
