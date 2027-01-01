import GrahamR.PhysicalAtlasCycles

namespace GrahamR
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Count a full atlas of physical triples. A blocked transition must
    activate a cheap event. Every marked triple is assigned a distinct
    active marked event. -/
theorem atlas_event_count {E M : Type*} [Fintype E] [Fintype M]
    (col : Fin 3 → Fin 6 → Bool) (hc : BothColours col)
    (a : (j : Fin 6) → Triple col j → CycleNode)
    (hf : ∀ q : Choices col, ∀ j (i : Fin 2),
      (cycleSwapRaw (cycleCode (a j ((choiceSplit col j) q).1))).testBit (faceIndex i).val =
        !((cycleCode (a (j+1) ((choiceSplit col (j+1)) q).1)).testBit (faceIndex i).val))
    (cheap : E → Bool) (marked : M → Bool)
    (hb : ∀ q : Choices col, ∀ j,
      BlockedStep (a j ((choiceSplit col j) q).1)
        (a (j+1) ((choiceSplit col (j+1)) q).1) → ∃ e, cheap e = true)
    (hm : (Σ j : Fin 6, {t : Triple col j // cycleMark (a j t) = true}) ↪
      {m : M // marked m = true}) :
    15 ≤ 15 * (Finset.univ.filter fun e => cheap e = true).card +
      (Finset.univ.filter fun m => marked m = true).card := by
  classical
  let v (q : Choices col) (j : Fin 6) := a j ((choiceSplit col j) q).1
  by_cases h : ∃ q j, BlockedStep (v q j) (v q (j+1))
  · obtain ⟨q,j,hj⟩ := h
    obtain ⟨e,he⟩ := hb q j hj
    have hp : 0 < (Finset.univ.filter fun e => cheap e = true).card :=
      Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    omega
  · let mark (j : Fin 6) (t : Triple col j) := cycleMark (a j t)
    have hr (q : Choices col) (j : Fin 6) : cycleRule (v q j) (v q (j+1)) = true :=
      rule_of_clear _ _ (hf q j) (fun hh => h ⟨q,j,hh⟩)
    have hcount := marked_count_of_cycle col hc mark v hr (fun q j => rfl)
    have hh := Fintype.card_le_of_injective hm hm.injective
    simp only [Fintype.card_sigma, Fintype.card_subtype] at hh
    change (∑ j : Fin 6, (Finset.univ.filter fun t => cycleMark (a j t) = true).card) ≤
      (Finset.univ.filter fun m => marked m = true).card at hh
    exact hcount.trans (hh.trans (Nat.le_add_left _ _))

/-- Turn the two kinds of active events into the unit-incidence count
    used by the integer budget. -/
theorem atlas_incidence_count {E M : Type*} [Fintype E] [Fintype M]
    (cheap : E → Bool) (marked : M → Bool) :
    (∑ z : (E × Fin 15) ⊕ M, if (Sum.elim (fun p : E × Fin 15 => cheap p.1) marked z) then 1 else 0) =
      15 * (Finset.univ.filter fun e => cheap e = true).card +
        (Finset.univ.filter fun m => marked m = true).card := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hh (e : E) : (∑ _k : Fin 15, if cheap e then 1 else 0) =
      (if cheap e then 15 else 0) := by cases cheap e <;> simp
  change (∑ e : E, ∑ _k : Fin 15, if cheap e then 1 else 0) +
    (∑ m : M, if marked m then 1 else 0) = _
  simp_rw [hh]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp [Nat.mul_comm]

end
end GrahamR
