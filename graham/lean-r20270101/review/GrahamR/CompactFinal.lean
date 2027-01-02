import GrahamR.CapacityAssemblyCompact
import GrahamR.PlanFaceStrong
import GrahamR.PlanStrength
import GrahamR.PlanExactCodes
import GrahamR.GeometricInterface

namespace GrahamR.CompactResult
open GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def midSingle {a : CycleNode}
    (h : cycleBlockedSingle a = true ∨ cycleMark a = true) : SingleCapacity a 53 4536 := by
  let I := planInfo a
  refine { B := plainBase (nodeBase a) (planMask a)
           base := rfl
           cover := I.table.cover _
           codes := planExactCodeSmall a h
           cap := fun e => if e then strongMT a else planMF a
           bound := ?_
           mask := planMask_lt a
           large := strongSingleSmall a h
           dpos := by decide }
  intro e
  cases e with
  | false => exact I.falseBound h
  | true => exact strongTrueBound a

private def midJoint {a b : CycleNode} (h : cycleBlockedPair a b = true)
    (t d : ℕ) (ht : strongMT a + strongMT b < t)
    (hc : fastFaceBudget (planInfo a).table.values (planInfo b).table.values ≤ d)
    (hd : 0 < d) : JointCapacity a b t d := by
  let I := planInfo a
  let J := planInfo b
  refine { A := plainBase (nodeBase a) (planMask a)
           B := plainBase (nodeBase b) (planMask b)
           left := rfl
           right := rfl
           cover := I.table.jointCover J.table _ _
           codes := (jointCodes_card_fastFace I.table J.table).trans hc
           ma := strongMT a, mb := strongMT b
           boundA := strongTrueBound a
           boundB := strongTrueBound b
           maskA := planMask_lt a
           maskB := planMask_lt b
           large := ht
           dpos := hd }

private def midCapacities (g : SlotEvent) : SlotCapacity g := by
  rcases g with ⟨e,k⟩|m
  · rcases e with ⟨s,a⟩|⟨s,ab⟩
    · exact midSingle (Or.inl a.property)
    · by_cases hh : 40 < strongMT ab.val.1 + strongMT ab.val.2
      · simp only [SlotCapacity, CompactData.row, if_pos hh]
        exact midJoint ab.property 43 (419368) (strongJointSmall _ _ ab.property)
          (planJointFaceHighSmall _ _ ab.property hh) (by decide)
      · simp only [SlotCapacity, CompactData.row, if_neg hh]
        exact midJoint ab.property 41 (2^20) (by omega)
          (planJointFaceSmall _ _ ab.property) (by decide)
  · exact midSingle (Or.inr m.2.property)

/-- The construction forces a monochromatic coplanar clique in this dimension. -/
theorem compact_forces_dimension : Forces (dimension CompactData.p) := by
  apply forces_of_selected
  intro l₀ l₁ l₂ u v w χ hs hn ha hu hv hw h₀ h₁ h₂
  have h : SlotGeometryMid := slotGeometry_of_capacities midCapacities
  obtain ⟨r⟩ := h u v w hu hv hw h₀ h₁ h₂ χ hs hn ha
  exact physical_slots_impossible_Mid hu hv hw h₀ h₁ h₂ hs hn ha r CompactData.sum_cost

/-- A fully realized bound using separate budgets for single and joint slots. -/
theorem compact_upper_bound : Nstar < tower 3 36249 := by
  have hh : Nstar ≤ dimension CompactData.p := Nat.sInf_le compact_forces_dimension
  have ht := dimension_lt_tower CompactData.p (by rw [CompactData.p_eq]; decide)
  have he : 2 * CompactData.p + 9 = 36249 := by rw [CompactData.p_eq]
  rw [he] at ht
  exact hh.trans_lt ht

/-- Every dimension at least the displayed tower has the geometric property. -/
theorem compact_forces_tower : Forces (tower 3 36249) := by
  have ht := dimension_lt_tower CompactData.p (by rw [CompactData.p_eq]; decide)
  have he : 2 * CompactData.p + 9 = 36249 := by rw [CompactData.p_eq]
  rw [he] at ht
  exact GeometricInterface.forces_mono (Nat.le_of_lt ht) compact_forces_dimension

/-- The formal result implies the dimension bound in Furukawa's 2026 paper. -/
theorem compact_nstar_lt_tetration16 : Nstar < tower 16 1 :=
  compact_upper_bound.trans GeometricInterface.tower16_above

end
end GrahamR.CompactResult
