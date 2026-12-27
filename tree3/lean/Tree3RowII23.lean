import Tree3RowIII2

/-! Rows II-2 and II-3, and a shared encoding interface for further rows.
All proofs are candidates pending local Lean compilation. -/
namespace WeakTree3
namespace ForkCode

-- Every suffix tree avoiding S3 and Q has a genuine code by V4.
-- A third forbidden fork excludes its coordinatewise upper orthant.
theorem avoids_orthant {T : RootedTree} {p : ForkCode} (hp : T.Represents p)
    {h a b : Nat} (hb : 1 ≤ b)
    (hf : ¬ Embeds (Shape.fork h a b).tree T) :
    ¬ (h ≤ p.h ∧ a ≤ p.a ∧ b ≤ p.b) := by
  rintro ⟨hh,ha,hbb⟩
  have hpos : p.b ≠ 0 := by omega
  have he : Embeds (Shape.fork h a b).tree p.shape.tree := by
    simpa [shape,hpos] using Shape.fork_embedding_sufficient hh ha hbb
  exact hf (embeds_trans he hp.2.2.2)

-- A reusable initial-state lemma. Only the layer lower bound needs proof;
-- all initial caps are infinite.
theorem allowed_initial {mins cs : List Nat} {p : ForkCode}
    (hh : p.h < mins.length) (hb : mins.getD p.h 0 ≤ p.b)
    (ha : p.b ≤ p.a) : Allowed mins (initial mins cs) p := by
  refine ⟨hh,hb,ha,?_⟩
  intro c hc
  have he : (initial mins cs).caps.getD p.h none = none := by
    simp [initial,List.getD,hh]
  rw [he] at hc
  contradiction

-- Retain the h=0 and h=1 layers of the recurrence.
theorem low_fork_allowed {p : ForkCode} (hp : p.genuine) (hh : p.h ≤ 1) (cs : List Nat) :
    Allowed [0,1] (initial [0,1] cs) p := by
  apply allowed_initial
  · simp; omega
  · have hb := hp.2
    interval_cases h : p.h <;> simp [h] at * <;> omega
  · exact hp.1

theorem zero_fork_allowed {p : ForkCode} (hp : p.genuine) (hh : p.h = 0) (cs : List Nat) :
    Allowed [0] (initial [0] cs) p := by
  apply allowed_initial
  · simp [hh]
  · simp [hh]
  · exact hp.1

-- II-2: high handles must have two unit arms.
def II2Legal (p : ForkCode) : Prop := p.genuine ∧ (2 ≤ p.h → p.a = 1 ∧ p.b = 1)

def encodeII2 (p : ForkCode) : Mixed.Item :=
  if p.h ≤ 1 then .fork p else .chain 5 (p.h-2)

theorem II2_legal_of_avoids {T : RootedTree} {p : ForkCode} (hp : T.Represents p)
    (hf : ¬ Embeds (Shape.fork 2 2 1).tree T) : p.II2Legal := by
  refine ⟨hp.1,?_⟩
  intro hh
  have hn := avoids_orthant hp (by decide : 1 ≤ 1) hf
  have hba := hp.1.1
  have hz := hp.1.2
  have hpos : 1 ≤ p.b := by
    by_contra h
    have he : p.b = 0 := by omega
    have := hz he
    omega
  have ha : p.a < 2 := by by_contra h; exact hn ⟨hh,by omega,hpos⟩
  exact ⟨by omega,by omega⟩

theorem II2_cost {p : ForkCode} (hp : p.II2Legal) : (encodeII2 p).cost = p.cost := by
  unfold encodeII2
  split_ifs with hh
  · rfl
  · obtain ⟨ha,hb⟩ := hp.2 (by omega)
    simp only [Mixed.Item.cost,cost,ha,hb]
    omega

theorem II2_allowed {p : ForkCode} (hp : p.II2Legal) :
    (encodeII2 p).Allowed [0,1] (initial [0,1] [5]) := by
  unfold encodeII2
  split_ifs with hh
  · exact low_fork_allowed hp.1 hh [5]
  · simp [Mixed.Item.Allowed,initial]

theorem II2_le {p q : ForkCode} (hp : p.II2Legal) (hq : q.II2Legal)
    (he : (encodeII2 p).le (encodeII2 q)) : p.le q := by
  by_cases hh : p.h ≤ 1 <;> by_cases hk : q.h ≤ 1
  · simpa [encodeII2,hh,hk,Mixed.Item.le] using he
  · simp [encodeII2,hh,hk,Mixed.Item.le] at he
  · simp [encodeII2,hh,hk,Mixed.Item.le] at he
  · obtain ⟨ha,hb⟩ := hp.2 (by omega)
    obtain ⟨hA,hB⟩ := hq.2 (by omega)
    have h : p.h-2 ≤ q.h-2 := by simpa [encodeII2,hh,hk,Mixed.Item.le] using he
    exact ⟨by omega,by omega,by omega⟩

-- II-3: positive handles have one of (1,1), (2,1), (2,2).
-- Minimum size 2+a+b identifies each chain uniquely.
def II3Legal (p : ForkCode) : Prop := p.genuine ∧ (0 < p.h → p.a ≤ 2)

def encodeII3 (p : ForkCode) : Mixed.Item :=
  if p.h = 0 then .fork p else .chain (2+p.a+p.b) (p.h-1)

theorem II3_legal_of_avoids {T : RootedTree} {p : ForkCode} (hp : T.Represents p)
    (hf : ¬ Embeds (Shape.fork 1 3 1).tree T) : p.II3Legal := by
  refine ⟨hp.1,?_⟩
  intro hh
  have hn := avoids_orthant hp (by decide : 1 ≤ 1) hf
  have hz := hp.1.2
  have hpos : 1 ≤ p.b := by
    by_contra h
    have he : p.b = 0 := by omega
    have := hz he
    omega
  by_contra h
  exact hn ⟨by omega,by omega,hpos⟩

theorem II3_cost {p : ForkCode} (_hp : p.II3Legal) : (encodeII3 p).cost = p.cost := by
  unfold encodeII3
  split_ifs with hh
  · rfl
  · simp only [Mixed.Item.cost,cost]
    omega

theorem II3_allowed {p : ForkCode} (hp : p.II3Legal) :
    (encodeII3 p).Allowed [0] (initial [0] [4,5,6]) := by
  unfold encodeII3
  split_ifs with hh
  · exact zero_fork_allowed hp.1 hh [4,5,6]
  · have ha := hp.2 (by omega)
    have hb := hp.1.1
    have hz := hp.1.2
    have hpos : 1 ≤ p.b := by
      by_contra h
      have he : p.b = 0 := by omega
      have := hz he
      omega
    change 2+p.a+p.b ∈ ([4,5,6] : List Nat)
    simp only [List.mem_cons,List.mem_singleton]
    omega

theorem II3_le {p q : ForkCode} (hp : p.II3Legal) (hq : q.II3Legal)
    (he : (encodeII3 p).le (encodeII3 q)) : p.le q := by
  by_cases hh : p.h=0 <;> by_cases hk : q.h=0
  · simpa [encodeII3,hh,hk,Mixed.Item.le] using he
  · simp [encodeII3,hh,hk,Mixed.Item.le] at he
  · simp [encodeII3,hh,hk,Mixed.Item.le] at he
  · have ha := hp.2 (by omega)
    have hA := hq.2 (by omega)
    have hb := hp.1.1
    have hB := hq.1.1
    have hz := hp.1.2
    have hZ := hq.1.2
    have hpos : 1 ≤ p.b := by
      by_contra h
      have e : p.b = 0 := by omega
      exact hh (hz e)
    have hpos' : 1 ≤ q.b := by
      by_contra h
      have e : q.b = 0 := by omega
      exact hk (hZ e)
    have h : (2+p.a+p.b=2+q.a+q.b) ∧ p.h-1≤q.h-1 := by
      simpa [encodeII3,hh,hk,Mixed.Item.le] using he
    exact ⟨by omega,by omega,by omega⟩

end ForkCode

-- Any encoding of genuine fork codes that preserves the retained order
-- and does not increase vertex costs can use the same mixed simulation.
-- Keeping the actual Run witness is useful for the global RowCover.
theorem fork_encoding_run {n t : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad t seq) (mins chains : List Nat)
    (legal : ForkCode → Prop) (enc : ForkCode → Mixed.Item)
    (hr : ∀ i, ∃ p : ForkCode, (seq i).Represents p ∧ legal p)
    (hc : ∀ p, legal p → (enc p).cost ≤ p.cost)
    (ha : ∀ p, legal p → (enc p).Allowed mins (initial mins chains))
    (he : ∀ p q, legal p → legal q → (enc p).le (enc q) → p.le q) :
    ∃ s v, Run mins (initial mins chains) t s v ∧ t+n≤v := by
  classical
  choose p hp using hr
  let xs := List.ofFn (fun i => enc (p i))
  have hfit : Mixed.Fits t xs := by
    apply Mixed.fits_ofFn
    intro i
    have h := hc (p i) (hp i).2
    rw [(hp i).1.2.1] at h
    exact le_trans h (hb.1 i)
  have hbad : Mixed.Bad xs := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    have hij' := ForkCode.le_embeds (hp i).1.1 (hp j).1.1
      (he (p i) (p j) (hp i).2 (hp j).2 hle)
    exact hb.2 i j hij (embeds_trans (hp i).1.2.2.1 (embeds_trans hij' (hp j).1.2.2.2))
  have hall : ∀ x ∈ xs, x.Allowed mins (initial mins chains) := by
    change ∀ x ∈ List.ofFn (fun i => enc (p i)), x.Allowed mins (initial mins chains)
    rw [List.forall_mem_ofFn_iff]
    intro i
    exact ha (p i) (hp i).2
  obtain ⟨s,v,hs,hv⟩ := Mixed.simulate mins (initial mins chains) t xs
    (initial mins chains) t Run.start hfit hbad hall
  have hlen : xs.length=n := by simp [xs]
  exact ⟨s,v,hs,by omega⟩

theorem rowII2_suffix_run {n : Nat} (seq : Fin n → RootedTree) (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hq : ∀ i, ¬ Embeds Shape.q.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 2 2 1).tree (seq i)) :
    ∃ s v, Run [0,1] (initial [0,1] [5]) 7 s v ∧ 7+n≤v := by
  apply fork_encoding_run seq hb [0,1] [5] ForkCode.II2Legal ForkCode.encodeII2
  · intro i
    obtain ⟨p,hp⟩ := (seq i).forbidden_star_q_representation (hs i) (hq i)
    exact ⟨p,hp,ForkCode.II2_legal_of_avoids hp (hf i)⟩
  · intro p hp; exact le_of_eq (ForkCode.II2_cost hp)
  · intro p hp; exact ForkCode.II2_allowed hp
  · intro p q hp hq he; exact ForkCode.II2_le hp hq he

theorem rowII3_suffix_run {n : Nat} (seq : Fin n → RootedTree) (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hq : ∀ i, ¬ Embeds Shape.q.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 1 3 1).tree (seq i)) :
    ∃ s v, Run [0] (initial [0] [4,5,6]) 7 s v ∧ 7+n≤v := by
  apply fork_encoding_run seq hb [0] [4,5,6] ForkCode.II3Legal ForkCode.encodeII3
  · intro i
    obtain ⟨p,hp⟩ := (seq i).forbidden_star_q_representation (hs i) (hq i)
    exact ⟨p,hp,ForkCode.II3_legal_of_avoids hp (hf i)⟩
  · intro p hp; exact le_of_eq (ForkCode.II3_cost hp)
  · intro p hp; exact ForkCode.II3_allowed hp
  · intro p q hp hq he; exact ForkCode.II3_le hp hq he

-- A common prefix reduction, expressed only using embeddings into the
-- first three terms. It does not assume prefix enlargement is always possible.
theorem q_prefix_suffix {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3≤len) (P : Shape)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree)
    (hf : Embeds (seq ⟨2,by omega⟩) P.tree) :
    ∃ tail : Fin (len-3) → RootedTree, BudgetBad 7 tail ∧
      (∀ i, ¬ Embeds Shape.star3.tree (tail i)) ∧
      (∀ i, ¬ Embeds Shape.q.tree (tail i)) ∧
      (∀ i, ¬ Embeds P.tree (tail i)) := by
  let f : Fin (len-3) → Fin len := fun i => ⟨i.val+3,by have hi := i.isLt; omega⟩
  let tail : Fin (len-3) → RootedTree := seq ∘ f
  refine ⟨tail,?_,?_,?_,?_⟩
  · constructor
    · intro i
      have hi := hb.1 (f i)
      change (seq (f i)).n ≤ 7 + i.val
      change (seq (f i)).n ≤ i.val + 3 + 4 at hi
      omega
    · intro i j hij
      exact hb.2 (f i) (f j) (by change i.val + 3 < j.val + 3; have hi : i.val < j.val := hij; omega)
  · intro i hi
    exact hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val + 3; omega) (embeds_trans hs hi)
  · intro i hi
    exact hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val + 3; omega) (embeds_trans hq hi)
  · intro i hi
    exact hb.2 ⟨2,by omega⟩ (f i) (by change 2 < i.val + 3; omega) (embeds_trans hf hi)

theorem rowII2_prefix_bound {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3≤len)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree)
    (hf : Embeds (seq ⟨2,by omega⟩) (Shape.fork 2 2 1).tree) : len≤50331640 := by
  obtain ⟨tail,ht,h1,h2,h3⟩ := q_prefix_suffix seq hb hlen (.fork 2 2 1) hs hq hf
  obtain ⟨s,v,hr,hv⟩ := rowII2_suffix_run tail ht h1 h2 h3
  have h := row_II_2_bound hr
  omega

theorem rowII3_prefix_bound {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3≤len)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree)
    (hf : Embeds (seq ⟨2,by omega⟩) (Shape.fork 1 3 1).tree) : len≤196600 := by
  obtain ⟨tail,ht,h1,h2,h3⟩ := q_prefix_suffix seq hb hlen (.fork 1 3 1) hs hq hf
  obtain ⟨s,v,hr,hv⟩ := rowII3_suffix_run tail ht h1 h2 h3
  have h := row_II_3_bound hr
  omega

end WeakTree3
