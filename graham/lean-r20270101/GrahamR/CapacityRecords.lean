import GrahamR.TableSelection
import Graham.LocalBounds

namespace GrahamR
open Graham
set_option maxHeartbeats 4000000

/-- Two profiles are compatible when a local five-cube realizes them. -/
def PairCompatible (b : BaseData) (x y : Profile) : Prop :=
  ∃ f : EdgeKey → Bool, Local5 b.g b.compareMask f ∧
    horizontalProfile f false = x ∧ horizontalProfile f true = y

theorem compatible_capacity {b : BaseData} {m : Bool → ℕ} {t : ℕ}
    (hb : ∀ e, LocalBound b e (m e)) (H : Fin t → Profile)
    (hg : ∀ i, GoodProfile b.g (H i))
    (hp : ∀ i j, i < j → PairCompatible b (H i) (H j)) :
    t ≤ m false + m true := by
  classical
  have h0 := hb false t H hg hp
  have h1 := hb true t H hg hp
  have he : (Finset.univ.filter fun i => H i 26 = true) =
      (Finset.univ.filter fun i => ¬ H i 26 = false) := by
    ext i
    cases h : H i 26 <;> simp [h]
  have hh := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin t))) (fun i => H i 26 = false)
  rw [← he, Finset.card_univ, Fintype.card_fin] at hh
  exact hh ▸ Nat.add_le_add h0 h1

/-- Equal row records would realize an over-capacity list of profiles. -/
theorem single_record_injective {X R : Type*} {b : BaseData}
    {m : Bool → ℕ} {t : ℕ}
    (hb : ∀ e, LocalBound b e (m e)) (ht : m false + m true < t)
    (H : X → Fin t → Profile) (hg : ∀ x i, GoodProfile b.g (H x i))
    (record : X → R)
    (hp : ∀ x y, x ≠ y → record x = record y →
      ∀ i j, i < j → PairCompatible b (H x i) (H x j)) :
    Function.Injective record := by
  intro x y he
  by_contra hxy
  have hh := compatible_capacity hb (H x) (hg x) (hp x y hxy he)
  omega

/-- In the joint case the two lists have opposite central colours.
    Both local capacities apply to the colour-true side. -/
theorem joint_capacity {a b : BaseData} {u v t : ℕ}
    (ha : LocalBound a true u) (hb : LocalBound b true v)
    (H K : Fin t → Profile) (hg : ∀ i, GoodProfile a.g (H i))
    (hk : ∀ i, GoodProfile b.g (K i))
    (hf : ∀ i, H i 26 = !(K i 26))
    (hp : ∀ i j, i < j → PairCompatible a (H i) (H j))
    (hq : ∀ i j, i < j → PairCompatible b (K i) (K j)) :
    t ≤ u + v := by
  classical
  have h0 := ha t H hg hp
  have h1 := hb t K hk hq
  have he : (Finset.univ.filter fun i => K i 26 = true) =
      (Finset.univ.filter fun i => ¬ H i 26 = true) := by
    ext i
    have := hf i
    cases h : H i 26 <;> cases h' : K i 26 <;> simp_all
  have hh := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin t))) (fun i => H i 26 = true)
  rw [← he, Finset.card_univ, Fintype.card_fin] at hh
  exact hh ▸ Nat.add_le_add h0 h1

theorem joint_record_injective {X R : Type*} {a b : BaseData}
    {u v t : ℕ} (ha : LocalBound a true u) (hb : LocalBound b true v)
    (ht : u + v < t) (H K : X → Fin t → Profile)
    (hg : ∀ x i, GoodProfile a.g (H x i)) (hk : ∀ x i, GoodProfile b.g (K x i))
    (hf : ∀ x i, H x i 26 = !(K x i 26))
    (record : X → R)
    (hp : ∀ x y, x ≠ y → record x = record y →
      (∀ i j, i < j → PairCompatible a (H x i) (H x j)) ∧
      (∀ i j, i < j → PairCompatible b (K x i) (K x j))) :
    Function.Injective record := by
  intro x y he
  by_contra hxy
  have hh := joint_capacity ha hb (H x) (K x) (hg x) (hk x) (hf x)
    (hp x y hxy he).1 (hp x y hxy he).2
  omega

end GrahamR
