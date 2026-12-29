import Graham.RecordModels

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham
attribute [local irreducible] jointSet rawProjections

/-- Count horizontal positions using their arrays of retained slice-pair profiles. -/
theorem single_records_bound {X : Type*} [Fintype X] (a : RawBase) (t : ℕ)
    (v : X → PairIndex t → Profile)
    (hv : ∀ x i, GoodProfile (rawId a) (v x i))
    (hsep : ∀ x y, x ≠ y →
      (∀ i, trims (v x i) a.mask = trims (v y i) a.mask) → False) :
    Fintype.card X ≤ (projectionSize a)^(t.choose 2) := by
  classical
  let f : X → PairIndex t → ↥(rawProjections a) :=
    fun x i => ⟨trims (v x i) a.mask, trims_mem_rawProjections (hv x i)⟩
  have hi : Function.Injective f := by
    intro x y h
    by_contra hxy
    apply hsep x y hxy
    intro i
    exact congrArg Subtype.val (congrFun h i)
  have hc := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_fun, pairIndex_card, Fintype.card_coe, projectionSize] using hc

/-- The two-cube version counts joint retained profiles. -/
theorem joint_records_bound {X : Type*} [Fintype X] (a b : RawBase) (t : ℕ)
    (u v : X → PairIndex t → Profile)
    (hu : ∀ x i, GoodProfile (rawId a) (u x i))
    (hv : ∀ x i, GoodProfile (rawId b) (v x i))
    (ha : FaceRetained a.mask) (hb : FaceRetained b.mask)
    (hf : ∀ x i, SharedFace (u x i) (v x i))
    (hsep : ∀ x y, x ≠ y →
      (∀ i, trims (u x i) a.mask = trims (u y i) a.mask) →
      (∀ i, trims (v x i) b.mask = trims (v y i) b.mask) → False) :
    Fintype.card X ≤ (joint a b)^(t.choose 2) := by
  classical
  let f : X → PairIndex t → ↥(jointSet a b) :=
    fun x i => ⟨(trims (u x i) a.mask, trims (v x i) b.mask),
      @trims_mem_jointSet a b (u x i) (v x i) (hu x i) (hv x i) ha hb (hf x i)⟩
  have hi : Function.Injective f := by
    intro x y h
    by_contra hxy
    apply hsep x y hxy
    · intro i
      exact congrArg (fun z : ↥(jointSet a b) => z.val.1) (congrFun h i)
    · intro i
      exact congrArg (fun z : ↥(jointSet a b) => z.val.2) (congrFun h i)
  have hc : Fintype.card X ≤ (jointSet a b).card ^ (t.choose 2) := by
    simpa only [Fintype.card_fun, pairIndex_card, Fintype.card_coe] using
      Fintype.card_le_of_injective f hi
  exact hc.trans (Nat.pow_le_pow_left (jointSet_card_le a b) _)

end Graham
