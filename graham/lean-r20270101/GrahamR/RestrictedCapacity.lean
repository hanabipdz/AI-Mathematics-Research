import GrahamR.CapacityRecords
import Mathlib.Data.Finset.Sort

namespace GrahamR
open Graham
set_option maxHeartbeats 4000000

/-- A local bound applies to any ordered sublist with the specified colour. -/
theorem localBound_subset {B : BaseData} {e : Bool} {m t : ℕ}
    (hb : LocalBound B e m) (H : Fin t → Profile)
    (hg : ∀ i, GoodProfile B.g (H i)) (I : Finset (Fin t))
    (hc : ∀ i ∈ I, H i 26 = e)
    (hp : ∀ i ∈ I, ∀ j ∈ I, i < j → PairCompatible B (H i) (H j)) :
    I.card ≤ m := by
  classical
  let f : Fin I.card ↪o Fin t := I.orderEmbOfFin rfl
  have hf (i : Fin I.card) : f i ∈ I := Finset.orderEmbOfFin_mem _ _ _
  have hh := hb I.card (H ∘ f) (fun i => hg (f i))
    (fun i j hij => hp _ (hf i) _ (hf j) (f.lt_iff_lt.mpr hij))
  have he : (Finset.univ.filter fun i => (H ∘ f) i 26 = e) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    exact iff_true_intro (hc _ (hf i))
  rw [he, Finset.card_univ, Fintype.card_fin] at hh
  exact hh

/-- Cross-colour pairs need no compatibility witness for this bound. -/
theorem compatible_capacity_same_colour {B : BaseData} {m : Bool → ℕ} {t : ℕ}
    (hb : ∀ e, LocalBound B e (m e)) (H : Fin t → Profile)
    (hg : ∀ i, GoodProfile B.g (H i))
    (hp : ∀ i j, i < j → H i 26 = H j 26 → PairCompatible B (H i) (H j)) :
    t ≤ m false + m true := by
  classical
  let I (e : Bool) := Finset.univ.filter fun i => H i 26 = e
  have hh (e : Bool) : (I e).card ≤ m e := by
    apply localBound_subset (hb e) H hg (I e)
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj hij
      exact hp i j hij (((Finset.mem_filter.mp hi).2).trans (Finset.mem_filter.mp hj).2.symm)
  have he : I true = Finset.univ.filter (fun i => ¬ H i 26 = false) := by
    ext i
    cases h : H i 26 <;> simp [I, h]
  have hs := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin t))) (fun i => H i 26 = false)
  rw [← he, Finset.card_univ, Fintype.card_fin] at hs
  exact hs ▸ Nat.add_le_add (hh false) (hh true)

/-- The joint bound needs compatibility only inside the true-colour
    class of each of the two opposite profiles. -/
theorem joint_capacity_same_colour {A B : BaseData} {u v t : ℕ}
    (ha : LocalBound A true u) (hb : LocalBound B true v)
    (H K : Fin t → Profile) (hg : ∀ i, GoodProfile A.g (H i))
    (hk : ∀ i, GoodProfile B.g (K i)) (hf : ∀ i, H i 26 = !(K i 26))
    (hp : ∀ i j, i < j → H i 26 = true → H j 26 = true → PairCompatible A (H i) (H j))
    (hq : ∀ i j, i < j → K i 26 = true → K j 26 = true → PairCompatible B (K i) (K j)) :
    t ≤ u + v := by
  classical
  let I := Finset.univ.filter fun i => H i 26 = true
  let J := Finset.univ.filter fun i => K i 26 = true
  have hi : I.card ≤ u := by
    apply localBound_subset ha H hg I
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj hij
      exact hp i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hj : J.card ≤ v := by
    apply localBound_subset hb K hk J
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj hij
      exact hq i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have he : J = Finset.univ.filter (fun i => ¬ H i 26 = true) := by
    ext i
    have hh := hf i
    cases h : H i 26 <;> cases h' : K i 26 <;> simp_all [J]
  have hs := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin t))) (fun i => H i 26 = true)
  rw [← he, Finset.card_univ, Fintype.card_fin] at hs
  change I.card + J.card = t at hs
  omega

end GrahamR
