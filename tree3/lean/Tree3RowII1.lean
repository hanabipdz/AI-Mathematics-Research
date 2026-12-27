import Tree3TwoChains

/-! Row II-1: arbitrary real tree sequences with the exact prefix
S3, Q, F(3,1,1). This theorem does not assume a classification oracle.
It is still uncompiled candidate Lean source. -/
namespace WeakTree3
namespace ForkCode

-- Convert a finite indexed family into the existing list budget model.
theorem fits_ofFn {n t : Nat} (p : Fin n → ForkCode)
    (h : ∀ i, (p i).cost ≤ t+i.val) : Fits t (List.ofFn p) := by
  induction n generalizing t with
  | zero => simp [Fits]
  | succ n ih =>
      rw [List.ofFn_succ]
      refine ⟨?_,?_⟩
      · simpa using h 0
      · apply ih
        intro i
        have hi := h i.succ
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi

theorem allowed_II1 (p : ForkCode) (hg : p.genuine) (hh : p.h ≤ 2) :
    Allowed [0,1,1] (initial [0,1,1] []) p := by
  have ha := hg.1
  have hb := hg.2
  unfold Allowed initial
  have hlen : p.h < ([0,1,1] : List Nat).length := by simp; omega
  have hp3 : p.h = 0 ∨ p.h = 1 ∨ p.h = 2 := by omega
  refine ⟨hlen,?_,ha,?_⟩
  · rcases hp3 with h|h|h
    · simp [h]
    · simp [h]
      have hbne : p.b ≠ 0 := by intro h0; have := hb h0; omega
      omega
    · simp [h]
      have hbne : p.b ≠ 0 := by intro h0; have := hb h0; omega
      omega
  · intro c hc
    rcases hp3 with h|h|h <;> simp [h, initial] at hc

end ForkCode

-- A more reusable interface: every suffix tree avoids the three shapes.
-- This is stronger than requiring a particular choice of vertex numbering
-- for the first three terms, and follows automatically from a bad prefix.
theorem rowII1_suffix_bound {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hq : ∀ i, ¬ Embeds Shape.q.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 3 1 1).tree (seq i)) :
    3+n ≤ 844424930131960 := by
  classical
  have hrep : ∀ i : Fin n, ∃ p : ForkCode, (seq i).Represents p ∧ p.h ≤ 2 :=
    fun i => (seq i).rowII1_representation (hs i) (hq i) (hf i)
  choose p hp using hrep
  let ps := List.ofFn p
  have hfit : ForkCode.Fits 7 ps := by
    apply ForkCode.fits_ofFn
    intro i
    rw [(hp i).1.2.1]
    exact hb.1 i
  have hbad : ForkCode.TupleBad ps := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    have hij' : Embeds (p i).shape.tree (p j).shape.tree :=
      ForkCode.le_embeds (hp i).1.1 (hp j).1.1 hle
    exact hb.2 i j hij (embeds_trans (hp i).1.2.2.1 (embeds_trans hij' (hp j).1.2.2.2))
  have hall : ∀ q ∈ ps, ForkCode.Allowed [0,1,1] (initial [0,1,1] []) q := by
    change ∀ q ∈ List.ofFn p, ForkCode.Allowed [0,1,1] (initial [0,1,1] []) q
    rw [List.forall_mem_ofFn_iff]
    intro i
    exact ForkCode.allowed_II1 (p i) (hp i).1.1 (hp i).2
  have h := ForkCode.fork_row_bound ps hfit hbad hall
  have hlen : ps.length = n := by simp [ps]
  omega

-- Exact prefix, expressed by embeddings into the first three actual
-- trees. Equality/isomorphism of the prefix shapes is not required.
theorem rowII1_prefix_bound {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3 ≤ len)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree)
    (hf : Embeds (seq ⟨2,by omega⟩) (Shape.fork 3 1 1).tree) :
    len ≤ 844424930131960 := by
  let f : Fin (len-3) → Fin len := fun i => ⟨i.val+3,by have hi := i.isLt; omega⟩
  let tail : Fin (len-3) → RootedTree := seq ∘ f
  have htail : BudgetBad 7 tail := by
    constructor
    · intro i
      have hi := hb.1 (f i)
      change (seq (f i)).n ≤ 7+i.val
      change (seq (f i)).n ≤ i.val+3+4 at hi
      omega
    · intro i j hij
      exact hb.2 (f i) (f j) (by change i.val+3 < j.val+3; have hi : i.val < j.val := hij; omega)
  have hstar : ∀ i, ¬ Embeds Shape.star3.tree (tail i) := by
    intro i hi
    exact hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+3; omega) (embeds_trans hs hi)
  have hq' : ∀ i, ¬ Embeds Shape.q.tree (tail i) := by
    intro i hi
    exact hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+3; omega) (embeds_trans hq hi)
  have hfork : ∀ i, ¬ Embeds (Shape.fork 3 1 1).tree (tail i) := by
    intro i hi
    exact hb.2 ⟨2,by omega⟩ (f i) (by change 2 < i.val+3; omega) (embeds_trans hf hi)
  have h := rowII1_suffix_bound tail htail hstar hq' hfork
  omega

end WeakTree3
