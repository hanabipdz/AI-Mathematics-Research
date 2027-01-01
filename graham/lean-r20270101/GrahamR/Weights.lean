import GrahamR.Averaging
import GrahamR.CycleData

namespace GrahamR
open scoped BigOperators
set_option maxHeartbeats 4000000

abbrev BothColours (col : Fin 3 → Fin 6 → Bool) : Prop :=
  ∀ i b, ∃ e, col i e = b

theorem edge_count_sum (col : Fin 3 → Fin 6 → Bool) (i : Fin 3) :
    Fintype.card (Edge col i true) + Fintype.card (Edge col i false) = 6 := by
  classical
  have he : (Finset.univ.filter fun e => col i e = false) =
      (Finset.univ.filter fun e => ¬ col i e = true) := by
    ext e
    cases h : col i e <;> simp [h]
  have hh := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin 6))) (fun e => col i e = true)
  rw [← he, Finset.card_univ, Fintype.card_fin] at hh
  simpa only [Edge, Fintype.card_subtype] using hh

theorem edge_count_pos {col : Fin 3 → Fin 6 → Bool}
    (hc : BothColours col) (i : Fin 3) (b : Bool) :
    0 < Fintype.card (Edge col i b) := by
  obtain ⟨e,he⟩ := hc i b
  exact Fintype.card_pos_iff.mpr ⟨⟨e,he⟩⟩

noncomputable def edgeZ (col : Fin 3 → Fin 6 → Bool) (hc : BothColours col)
    (i : Fin 3) : Fin 5 :=
  ⟨Fintype.card (Edge col i true) - 1, by
    have h := edge_count_sum col i
    have h' := edge_count_pos hc i false
    omega⟩

theorem edge_count_true (col : Fin 3 → Fin 6 → Bool) (hc : BothColours col)
    (i : Fin 3) : Fintype.card (Edge col i true) = (edgeZ col hc i).val + 1 := by
  have hh := edge_count_pos hc i true
  dsimp only [edgeZ]
  omega

theorem edge_count_false (col : Fin 3 → Fin 6 → Bool) (hc : BothColours col)
    (i : Fin 3) : Fintype.card (Edge col i false) = 5 - (edgeZ col hc i).val := by
  have hh := edge_count_sum col i
  have ht := edge_count_true col hc i
  omega

theorem triple_card (col : Fin 3 → Fin 6 → Bool) (hc : BothColours col)
    (j : Fin 6) : Fintype.card (Triple col j) = walkWeight (edgeZ col hc) j := by
  classical
  unfold Triple walkWeight
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i hi
  cases h : walkPattern j i
  · simpa only [h, Bool.false_eq_true, ↓reduceIte] using edge_count_false col hc i
  · simpa only [h, ↓reduceIte] using edge_count_true col hc i

theorem choices_nonempty (col : Fin 3 → Fin 6 → Bool) (hc : BothColours col) :
    Nonempty (Choices col) := by
  classical
  exact ⟨fun i => (⟨(hc i false).choose, (hc i false).choose_spec⟩,
                   ⟨(hc i true).choose, (hc i true).choose_spec⟩)⟩

/-- Converts the six-step graph certificate into a count of distinct
    physical triples at their respective steps. -/
theorem marked_count_of_cycle (col : Fin 3 → Fin 6 → Bool)
    (hc : BothColours col) (mark : (j : Fin 6) → Triple col j → Bool)
    (v : Choices col → Fin 6 → CycleNode)
    (he : ∀ q j, cycleRule (v q j) (v q (j+1)) = true)
    (hm : ∀ q j, cycleMark (v q j) = mark j ((choiceSplit col j) q).1) :
    15 ≤ ∑ j : Fin 6, (Finset.univ.filter fun t => mark j t = true).card := by
  classical
  letI : Nonempty (Choices col) := choices_nonempty col hc
  apply marked_triple_count col mark 15
  intro q
  have hh := cycle_rule_weight (v q) (he q) (edgeZ col hc)
  simpa only [hm, triple_card col hc] using hh

end GrahamR
