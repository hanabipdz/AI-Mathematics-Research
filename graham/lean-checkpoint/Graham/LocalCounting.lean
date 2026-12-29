import Graham.CountingBase
import Graham.Basic
import Graham.Faces
import Graham.ProjectionCount

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham

/-- Distinct positions must have distinct arrays of pairwise slice records. -/
theorem position_bound {X : Type*} [Fintype X] (t D : ℕ)
    (record : X → PairIndex t → Fin D)
    (hi : Function.Injective record) : Fintype.card X ≤ D^(t.choose 2) := by
  have h := Fintype.card_le_of_injective record hi
  simpa [Fintype.card_fun, pairIndex_card] using h

def RealizesSlices (b : BaseData) {t : ℕ} (xs : Fin t → Profile) : Prop :=
  (∀ i, GoodProfile b.g (xs i)) ∧
  ∀ i j, i < j → ∃ f : EdgeKey → Bool, Local5 b.g b.compareMask f ∧
    horizontalProfile f false = xs i ∧ horizontalProfile f true = xs j

theorem single_capacity {b : BaseData} {t m0 m1 : ℕ}
    (x : Fin t → Profile) (hx : RealizesSlices b x)
    (h0 : LocalBound b false m0) (h1 : LocalBound b true m1) :
    t ≤ m0+m1 := by
  exact two_colour_capacity (fun i => x i 26) (h0 t x hx.1 hx.2)
    (h1 t x hx.1 hx.2)

theorem paired_capacity {a b : BaseData} {t m n : ℕ}
    (x y : Fin t → Profile) (hx : RealizesSlices a x)
    (hy : RealizesSlices b y)
    (hface : ∀ i, x i 26 = !(y i 26))
    (ha : LocalBound a true m) (hb : LocalBound b true n) :
    t ≤ m+n := by
  exact complementary_capacity (fun i => x i 26) (fun i => y i 26)
    hface (ha t x hx.1 hx.2) (hb t y hy.1 hy.2)

/-- The information extracted from two horizontal positions when a single
    tail cube is retained. The two positions have identical slice records. -/
def SingleCollision (b : BaseData) (t : ℕ) : Prop :=
  ∃ x : Fin t → Profile, RealizesSlices b x

def PairedCollision (a b : BaseData) (t : ℕ) : Prop :=
  ∃ x y : Fin t → Profile, RealizesSlices a x ∧ RealizesSlices b y ∧
    ∀ i, x i 26 = !(y i 26)

theorem single_collision_impossible {b : BaseData} {t m0 m1 : ℕ}
    (h0 : LocalBound b false m0) (h1 : LocalBound b true m1)
    (ht : m0+m1 < t) : ¬ SingleCollision b t := by
  rintro ⟨x, hx⟩
  exact (Nat.not_lt_of_ge (single_capacity x hx h0 h1)) ht

theorem paired_collision_impossible {a b : BaseData} {t m n : ℕ}
    (ha : LocalBound a true m) (hb : LocalBound b true n)
    (ht : m+n < t) : ¬ PairedCollision a b t := by
  rintro ⟨x, y, hx, hy, hxy⟩
  exact (Nat.not_lt_of_ge (paired_capacity x y hx hy hxy ha hb)) ht

/-- A record lists one projected slice-pair profile for each pair. -/
abbrev SliceRecord (t D : ℕ) := PairIndex t → Fin D

/-- If equal records would produce a forbidden collision, the position
    records are injective. This is used before the t-subset double count. -/
theorem record_injective_of_separation {X : Type*} {t D : ℕ}
    (r : X → SliceRecord t D) (bad : X → X → Prop)
    (sep : ∀ x y, x ≠ y → r x = r y → bad x y)
    (noBad : ∀ x y, ¬ bad x y) : Function.Injective r := by
  intro x y h
  by_contra hn
  exact noBad x y (sep x y hn h)

/-- The primitive relation used when forming an AB record. -/
def JointProjection (a b : RawBase) (x y : Profile) : Prop :=
  x ∈ rawProjections a ∧ y ∈ rawProjections b ∧ SharedFace x y

theorem joint_card_le (a b : RawBase) :
    (Finset.univ.filter (fun z : Profile × Profile => JointProjection a b z.1 z.2)).card ≤
      joint a b := by
  classical
  calc
    _ = (Finset.univ.filter fun z : Profile × Profile =>
        z.1 ∈ rawProjections a ∧ z.2 ∈ rawProjections b ∧ SharedFace z.1 z.2).card := by
      apply congrArg Finset.card
      apply Finset.ext
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, JointProjection]
    _ ≤ _ := shared_face_count (rawProjections a) (rawProjections b)

/-- A source mask must retain the face for the corresponding raw base. -/
theorem raw_masks_retain_face : ∀ a ∈ rawBases, FaceRetained a.mask := by
  have h : rawBases.all (fun a => (List.finRange 3).all fun u =>
      (List.finRange 3).all fun v =>
        maskHas a.mask (triple ((u.val : ℤ)-1) ((v.val : ℤ)-1) 0)) = true := by
    native_decide
  intro a ha u v
  have ha' := List.all_eq_true.mp h a ha
  have hu := List.all_eq_true.mp ha' u (List.mem_finRange u)
  exact List.all_eq_true.mp hu v (List.mem_finRange v)

end Graham
