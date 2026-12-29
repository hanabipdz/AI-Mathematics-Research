import Graham.PolicyCells
import Graham.PairedRecords

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham

theorem policyCell_exists (g : ↥selectedGroups) :
    ∃ c : PolicyCell, c.group = g := by
  rcases g with ⟨⟨tag,k⟩,hk⟩
  have hk' : k ∈ untaggedGroups := (Finset.mem_product.mp hk).2
  obtain ⟨q,hq,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hk')
  rcases q with ⟨i,j,m⟩
  obtain ⟨a,ha,b,hb,hai,hbj,_,_,_⟩ := policy_entry_ready hq
  have hm : (a.code,b.code,m) ∈ policy := by simpa only [hai,hbj] using hq
  refine ⟨⟨tag,a,b,m,ha,hb,hm⟩,?_⟩
  apply Subtype.ext
  change (tag,groupKey m a.code b.code) = (tag,k)
  simpa only [hai,hbj] using congrArg (fun z => (tag,z)) he

theorem PolicyCell.groupValues_eq (c : PolicyCell) :
    groupValues c.group.val = choiceValues c.mode c.left c.right := by
  cases h : c.mode with
  | AB => simp [PolicyCell.group, groupValues, groupKey, h,
      raw_find c.left c.left_mem, raw_find c.right c.right_mem]
  | A => simp [PolicyCell.group, groupValues, groupKey, h,
      raw_find c.left c.left_mem, choiceValues]
  | B => simp [PolicyCell.group, groupValues, groupKey, h,
      raw_find c.right c.right_mem, choiceValues]

/-- The two systems and their shared faces in the joint mode. -/
structure PairedSliceSystems (a b : RawBase) (t : ℕ) (X : Type*) where
  left : SliceSystem a t X
  right : SliceSystem b t X
  horizontal_face : ∀ x y, x ≠ y → ∀ i,
    SharedFace (left.horizontal x y i) (right.horizontal x y i)
  slice_face : ∀ x ij, SharedFace (left.slice x ij) (right.slice x ij)

/-- Only the selected cube is needed in a single-table mode. -/
def CellSystems (c : PolicyCell) (X : Type) (t : ℕ) : Type :=
  match c.mode with
  | .AB => PairedSliceSystems c.left c.right t X
  | .A => SliceSystem c.left t X
  | .B => SliceSystem c.right t X

/-- Turn the geometric systems for a policy cell into the record bound needed
    by the global counting argument. -/
theorem PolicyCell.positions_bound (c : PolicyCell) {X : Type} [Fintype X]
    (hp : PolicyCorrect) (hr : RawBounds)
    (sys : CellSystems c X (rowFor c.group).t) :
    Fintype.card X ≤ (rowFor c.group).D ^ ((rowFor c.group).t.choose 2) := by
  have hv := (c.groupValues_eq).symm.trans (rowFor_values hp c.group)
  cases hm : c.mode with
  | AB =>
    simp only [hm, choiceValues] at hv
    cases hu : capacityFor c.left true with
    | none => simp [hu] at hv
    | some u =>
      cases hv' : capacityFor c.right true with
      | none => simp [hu,hv'] at hv
      | some v =>
        have he : (rowFor c.group).t = u+v+1 ∧
            (rowFor c.group).D = joint c.left c.right := by
          simpa [hu,hv', eq_comm] using hv
        have hs : PairedSliceSystems c.left c.right (rowFor c.group).t X := by
          simpa only [CellSystems, hm] using sys
        rw [he.2]
        exact paired_positions_bound hs.left hs.right c.left_mem c.right_mem
          hs.horizontal_face hs.slice_face (hr _ c.left_mem true u hu)
          (hr _ c.right_mem true v hv') (by omega)
  | A =>
    simp only [hm, choiceValues] at hv
    cases hu : capacityFor c.left true with
    | none => simp [hu] at hv
    | some u =>
      cases hv' : capacityFor c.left false with
      | none => simp [hu,hv'] at hv
      | some v =>
        have he : (rowFor c.group).t = u+v+1 ∧
            (rowFor c.group).D = projectionSize c.left := by
          simpa [hu,hv', eq_comm] using hv
        have hs : SliceSystem c.left (rowFor c.group).t X := by
          simpa only [CellSystems, hm] using sys
        rw [he.2]
        exact hs.positions_bound (hr _ c.left_mem false v hv')
          (hr _ c.left_mem true u hu) (by omega)
  | B =>
    simp only [hm, choiceValues] at hv
    cases hu : capacityFor c.right true with
    | none => simp [hu] at hv
    | some u =>
      cases hv' : capacityFor c.right false with
      | none => simp [hu,hv'] at hv
      | some v =>
        have he : (rowFor c.group).t = u+v+1 ∧
            (rowFor c.group).D = projectionSize c.right := by
          simpa [hu,hv', eq_comm] using hv
        have hs : SliceSystem c.right (rowFor c.group).t X := by
          simpa only [CellSystems, hm] using sys
        rw [he.2]
        exact hs.positions_bound (hr _ c.right_mem false v hv')
          (hr _ c.right_mem true u hu) (by omega)

theorem PolicyCell.positions_bound_at (c : PolicyCell) (g : ↥selectedGroups)
    (he : c.group = g) {X : Type} [Fintype X]
    (hp : PolicyCorrect) (hr : RawBounds)
    (sys : CellSystems c X (rowFor g).t) :
    Fintype.card X ≤ (rowFor g).D ^ ((rowFor g).t.choose 2) := by
  subst g
  exact c.positions_bound hp hr sys

/-- Geometric data for all groups. The systems are indexed by a subset of
    slices and by the horizontal positions carrying that group on the subset. -/
structure CellGeometry where
  classify : Fin (2^budgetP) → Option ↥selectedGroups
  exceptionalBound : (Finset.univ.filter fun x => classify x = none).card ≤ exceptional
  layout : (g : ↥selectedGroups) →
    Fin (2^(budgetP-(rowFor g).b)) × Fin (2^(rowFor g).b) ≃ Fin (2^budgetP)
  cell : ↥selectedGroups → PolicyCell
  cell_group : ∀ g, (cell g).group = g
  systems : ∀ (g : ↥selectedGroups) (s : Finset (Fin (2^(rowFor g).b))),
    s.card = (rowFor g).t →
    CellSystems (cell g)
      {x : Fin (2^(budgetP-(rowFor g).b)) //
        ∀ i ∈ s, classify (layout g (x,i)) = some g} (rowFor g).t

/-- The geometric slice systems imply the global record bound in every mode. -/
def CellGeometry.toGridReduction (w : CellGeometry)
    (hp : PolicyCorrect) (hr : RawBounds) : GridReduction budgetP where
  classify := w.classify
  exceptionalBound := w.exceptionalBound
  layout := w.layout
  records := by
    intro g s hs
    have h := (w.cell g).positions_bound_at g (w.cell_group g) hp hr
      (w.systems g s hs)
    simpa only [Fintype.card_subtype] using h

theorem no_cellGeometry (hp : PolicyCorrect) (hr : RawBounds) :
    ¬ Nonempty CellGeometry := by
  rintro ⟨w⟩
  exact grid_impossible (w.toGridReduction hp hr)

end Graham
