import Graham.Reduction
import Graham.RecordCardinality
import Graham.GridGeometry

set_option maxRecDepth 100000
set_option maxHeartbeats 200000
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham

/-- Horizontal profiles and slice-pair profiles associated to a family of
    horizontal positions. A local certificate is supplied for each actual
    five-cube when the two slice projections agree. -/
structure SliceSystem (a : RawBase) (t : ℕ) (X : Type*) where
  horizontal : X → X → Fin t → Profile
  slice : X → PairIndex t → Profile
  slice_good : ∀ x ij, GoodProfile (rawId a) (slice x ij)
  horizontal_good : ∀ x y, x ≠ y → ∀ i, GoodProfile (rawId a) (horizontal x y i)
  local_cube : ∀ x y, x ≠ y → ∀ ij : PairIndex t,
    trims (slice x ij) a.mask = trims (slice y ij) a.mask →
    ∃ f : EdgeKey → Bool, Local5 (rawId a) a.mask f ∧
      horizontalProfile f false = horizontal x y ij.val.1 ∧
      horizontalProfile f true = horizontal x y ij.val.2

def SliceSystem.record {a : RawBase} {t : ℕ} {X : Type*}
    (s : SliceSystem a t X) (x : X) : PairIndex t → Profile :=
  fun ij => trims (s.slice x ij) a.mask

/-- Equal slice records at different positions realize all the horizontal
    profiles in a single local model. -/
theorem SliceSystem.realizes {a : RawBase} {t : ℕ} {X : Type*}
    (s : SliceSystem a t X) {x y : X} (hxy : x ≠ y)
    (he : s.record x = s.record y) :
    RealizesSlices (rawModel a) (s.horizontal x y) := by
  refine ⟨s.horizontal_good x y hxy, ?_⟩
  intro i j hij
  have hh := congrFun he (⟨(i,j),hij⟩ : PairIndex t)
  exact s.local_cube x y hxy ⟨(i,j),hij⟩ hh

/-- The single-table local capacities force distinct position records. -/
theorem SliceSystem.record_injective {a : RawBase} {t : ℕ} {X : Type*}
    (s : SliceSystem a t X) {m n : ℕ}
    (h0 : LocalBound (rawModel a) false m) (h1 : LocalBound (rawModel a) true n)
    (ht : m+n < t) : Function.Injective s.record := by
  intro x y he
  by_contra hxy
  exact single_collision_impossible h0 h1 ht
    ⟨s.horizontal x y, s.realizes hxy he⟩

/-- Two compatible systems use complementary horizontal colours. -/
theorem paired_record_injective {a b : RawBase} {t : ℕ} {X : Type*}
    (s : SliceSystem a t X) (z : SliceSystem b t X)
    (hface : ∀ x y, x ≠ y → ∀ i, SharedFace (s.horizontal x y i) (z.horizontal x y i))
    {m n : ℕ} (ha : LocalBound (rawModel a) true m)
    (hb : LocalBound (rawModel b) true n) (ht : m+n < t) :
    Function.Injective (fun x => (s.record x, z.record x)) := by
  intro x y he
  by_contra hxy
  have hs : s.record x = s.record y := congrArg Prod.fst he
  have hz : z.record x = z.record y := congrArg Prod.snd he
  apply paired_collision_impossible ha hb ht
  exact ⟨s.horizontal x y, z.horizontal x y, s.realizes hxy hs, z.realizes hxy hz,
    fun i => sharedFace_zero (hface x y hxy i)⟩

/-- Cardinal bounds for the records used by the single-table mode. -/
theorem SliceSystem.positions_bound {a : RawBase} {t : ℕ} {X : Type*} [Fintype X]
    (s : SliceSystem a t X) {m n : ℕ}
    (h0 : LocalBound (rawModel a) false m) (h1 : LocalBound (rawModel a) true n)
    (ht : m+n < t) : Fintype.card X ≤ (projectionSize a)^(t.choose 2) := by
  let f : X → PairIndex t → ↥(rawProjections a) := fun x ij =>
    ⟨s.record x ij, trims_mem_rawProjections
      -- A slice profile is obtained from a local cube, or supplied separately.
      (by
        exact s.slice_good x ij)⟩
  have hi : Function.Injective f := by
    intro x y h
    apply s.record_injective h0 h1 ht
    funext ij
    exact congrArg Subtype.val (congrFun h ij)
  simpa only [Fintype.card_fun, pairIndex_card, Fintype.card_coe, projectionSize] using
    Fintype.card_le_of_injective f hi

end Graham
