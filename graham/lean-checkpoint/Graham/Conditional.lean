import Graham.Arithmetic
import Graham.CellSystemsTypes
import Graham.Coordinates
import Graham.FrameAssemblyCore
import Graham.LocalCounting
import Graham.Occupancy
import Graham.PairedRecords
import Graham.PolicyCellExists
import Graham.PolicyCells
import Graham.PolicyProof
import Graham.RealGap
import Graham.ReductionTypes
import Graham.TailEmbedding
import Graham.ThreeBlocks
import Graham.WordTypes

noncomputable section

section

set_option maxRecDepth 100000

open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham

/-- Integer form of the power-mean estimate in the report. -/
theorem occupancy_bound {p b t D r : ℕ} (hb : b ≤ 60) (hbp : b ≤ p)
    (ht : 0 < t) (hr : 2^(60*t) * D^(t.choose 2) ≤ r^t * 2^(p-b))
    (a : Fin (2^(p-b)) → ℕ) (ha : ∀ x, a x ≤ 2^b)
    (hc : (∑ x, (a x).choose t) ≤ (2^b).choose t * D^(t.choose 2)) :
    (∑ x, a x) * budgetScale ≤
      2^p * ((t-1)*2^(60-b)+r) := by
  have hr' : budgetScale^t * D^(t.choose 2) ≤ r^t * 2^(p-b) := by
    simpa only [budgetScale, ← pow_mul] using hr
  have hh := occupancy_estimate ht a hc hr'
  have hNM : 2^(p-b)*2^b = 2^p := by
    rw [← pow_add, Nat.sub_add_cancel hbp]
  have hS : (2:ℕ)^60 = 2^b * 2^(60-b) := by
    rw [← pow_add, Nat.add_sub_of_le hb]
  calc
    _ = budgetScale * (∑ i, a i) := mul_comm _ _
    _ ≤ budgetScale * 2^(p-b) * (t-1) + 2^(p-b)*2^b*r := hh
    _ = (2^(p-b)*2^b) * ((t-1)*2^(60-b)+r) := by
      unfold budgetScale
      rw [hS]
      ring
    _ = _ := by rw [hNM]

def rowFor (k : ↥selectedGroups) : BudgetRow :=
  let td := (groupValues k.val).getD (0,0)
  (weights.find? (fun r => r.t == td.1 && r.D == td.2)).getD default

theorem rowFor_values (hp : PolicyCorrect) (g : ↥selectedGroups) :
    groupValues g.val = some ((rowFor g).t, (rowFor g).D) := by
  classical
  obtain ⟨r,hr,hv⟩ := hp.2.2.1 g.val g.property
  have hs : (weights.find? (fun q => q.t == r.t && q.D == r.D)).isSome = true :=
    List.find?_isSome.mpr ⟨r,hr,by simp⟩
  cases he : weights.find? (fun q => q.t == r.t && q.D == r.D) with
  | none => simp [he] at hs
  | some q =>
    have hq := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    have hrow : rowFor g = q := by simp [rowFor, hv, he]
    rw [hrow, hq.1, hq.2]
    exact hv

theorem rowFor_valid_of_policy (hp : PolicyCorrect) (g : ↥selectedGroups) :
    rowFor g ∈ weights := by
  classical
  obtain ⟨r,hr,hv⟩ := hp.2.2.1 g.val g.property
  have hs : (weights.find? (fun q => q.t == r.t && q.D == r.D)).isSome = true :=
    List.find?_isSome.mpr ⟨r,hr,by simp⟩
  cases he : weights.find? (fun q => q.t == r.t && q.D == r.D) with
  | none => simp [he] at hs
  | some q =>
    have hq := List.mem_of_find?_eq_some he
    simpa [rowFor, hv, he] using hq

theorem rowFor_valid (hp : PolicyCorrect) (g : ↥selectedGroups) : rowFor g ∈ weights :=
  rowFor_valid_of_policy hp g

theorem weights_pair_nodup : (weights.map fun r => (r.t,r.D)).Nodup := by
  native_decide

theorem rowFor_eq_iff (hp : PolicyCorrect) (g : ↥selectedGroups) (r : BudgetRow) (hr : r ∈ weights) :
    rowFor g = r ↔ groupValues g.val = some (r.t,r.D) := by
  constructor
  · intro he
    simpa [he] using rowFor_values hp g
  · intro he
    have hh := rowFor_values hp g
    rw [he] at hh
    have heq : ((rowFor g).t, (rowFor g).D) = (r.t,r.D) := Option.some.inj hh.symm
    exact List.inj_on_of_nodup_map weights_pair_nodup (rowFor_valid hp g) hr heq

theorem rowFor_fiber_card (hp : PolicyCorrect) (r : BudgetRow) (hr : r ∈ weights) :
    (Finset.univ.filter fun g : ↥selectedGroups => rowFor g = r).card =
      r.multiplicity := by
  classical
  rw [← hp.2.2.2 r hr]
  apply Finset.card_bij (fun g _ => g.val)
  · intro g hg
    exact Finset.mem_filter.mpr ⟨g.property,
      (rowFor_eq_iff hp g r hr).mp (Finset.mem_filter.mp hg).2⟩
  · intro a ha b hb he
    exact Subtype.ext he
  · intro k hk
    obtain ⟨hk,hv⟩ := Finset.mem_filter.mp hk
    exact ⟨⟨k,hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (rowFor_eq_iff hp ⟨k,hk⟩ r hr).mpr hv⟩, rfl⟩

theorem group_cost_sum (hp : PolicyCorrect) : (∑ k : ↥selectedGroups, (rowFor k).cost) = budgetW := by
  classical
  have hn : weights.Nodup := List.Nodup.of_map _ weights_pair_nodup
  calc
    _ = ∑ r ∈ weights.toFinset,
          ∑ g ∈ (Finset.univ.filter fun g : ↥selectedGroups => rowFor g = r),
            (rowFor g).cost := by
      rw [Finset.sum_fiberwise_eq_sum_filter]
      have he : (Finset.univ.filter fun g : ↥selectedGroups => rowFor g ∈ weights.toFinset) =
          Finset.univ := by
        ext g
        simp [rowFor_valid hp g]
      rw [he]
    _ = ∑ r ∈ weights.toFinset, r.multiplicity * r.cost := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := List.mem_toFinset.mp hr
      calc
        _ = ∑ _g ∈ (Finset.univ.filter fun g : ↥selectedGroups => rowFor g = r),
              r.cost := by
          apply Finset.sum_congr rfl
          intro g hg
          rw [(Finset.mem_filter.mp hg).2]
        _ = _ := by rw [Finset.sum_const, rowFor_fiber_card hp r hr']; simp
    _ = budgetW := by
      rw [List.sum_toFinset _ hn]
      exact weighted_cost

def rowCount (p b : ℕ) (g : ↥selectedGroups)
    (classify : Fin (2^p) → Option ↥selectedGroups)
    (layout : Fin (2^(p-b)) × Fin (2^b) ≃ Fin (2^p))
    (x : Fin (2^(p-b))) : ℕ :=
  (Finset.univ.filter fun s => classify (layout (x,s)) = some g).card

/-- Geometry supplies the partition and the two-position record bound for
    each chosen group. Each group may use its own split of the prefix. -/
structure GridReduction (p : ℕ) where
  classify : Fin (2^p) → Option ↥selectedGroups
  exceptionalBound : (Finset.univ.filter fun x => classify x = none).card ≤ exceptional
  layout : (g : ↥selectedGroups) →
    Fin (2^(p-(rowFor g).b)) × Fin (2^(rowFor g).b) ≃ Fin (2^p)
  records : ∀ (g : ↥selectedGroups) (s : Finset (Fin (2^(rowFor g).b))),
    s.card = (rowFor g).t →
    (Finset.univ.filter fun x =>
      ∀ i ∈ s, classify (layout g (x,i)) = some g).card ≤
        (rowFor g).D ^ ((rowFor g).t.choose 2)

theorem slice_double_count {H N t D : ℕ} (P : Fin H → Fin N → Prop)
    [DecidableRel P]
    (h : ∀ s : Finset (Fin N), s.card = t →
      (Finset.univ.filter fun x => ∀ i ∈ s, P x i).card ≤ D^(t.choose 2)) :
    (∑ x : Fin H, ((Finset.univ.filter (P x)).card).choose t) ≤
      N.choose t * D^(t.choose 2) := by
  classical
  let U := (Finset.univ : Finset (Fin N)).powersetCard t
  have he (x : Fin H) : (Finset.univ.filter (P x)).card.choose t =
      (U.filter fun s => ∀ i ∈ s, P x i).card := by
    rw [← Finset.card_powersetCard]
    congr 1
    ext s
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ,
      true_and, U]
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  calc
    _ = ∑ x : Fin H, (U.filter fun s => ∀ i ∈ s, P x i).card := by simp_rw [he]
    _ = ∑ s ∈ U, (Finset.univ.filter fun x => ∀ i ∈ s, P x i).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _s ∈ U, D^(t.choose 2) := by
      apply Finset.sum_le_sum
      intro s hs
      exact h s (Finset.mem_powersetCard.mp hs).2
    _ = _ := by simp [U]

theorem count_partition {p : ℕ} (w : GridReduction p) :
    2^p ≤ exceptional + ∑ g : ↥selectedGroups,
      ∑ x : Fin (2^(p-(rowFor g).b)),
        rowCount p (rowFor g).b g w.classify (w.layout g) x := by
  classical
  have he (g : ↥selectedGroups) :
      (∑ x : Fin (2^(p-(rowFor g).b)),
        rowCount p (rowFor g).b g w.classify (w.layout g) x) =
      (Finset.univ.filter fun x => w.classify x = some g).card := by
    simp only [rowCount, Finset.card_filter]
    rw [← Fintype.sum_prod_type (fun z =>
      if w.classify (w.layout g z) = some g then 1 else 0)]
    exact (w.layout g).sum_comp (fun x => if w.classify x = some g then 1 else 0)
  simp_rw [he]
  have hh : (Finset.univ.filter fun x => w.classify x = none).card +
      (∑ g : ↥selectedGroups, (Finset.univ.filter fun x => w.classify x = some g).card) =
      2^p := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hx (x : Fin (2^p)) :
        (if w.classify x = none then 1 else 0) +
          (∑ g : ↥selectedGroups, if w.classify x = some g then 1 else 0) = 1 := by
      cases hc : w.classify x with
      | none => simp
      | some g => simp
    simp_rw [hx]
    simp
  have he := w.exceptionalBound
  omega

theorem budget_impossible (A C K S W : ℕ)
    (ht : A ≤ K+C) (hc : C*S ≤ A*W)
    (hk : K*S < A) (hw : W+1 ≤ S) : False := by
  have hl : K*S + A*W < A*S := calc
    K*S + A*W < A + A*W := Nat.add_lt_add_right hk _
    _ = A*(W+1) := by ring
    _ ≤ A*S := Nat.mul_le_mul_left _ hw
  have hh : A*S ≤ K*S + A*W := calc
    A*S ≤ (K+C)*S := Nat.mul_le_mul_right _ ht
    _ = K*S + C*S := by ring
    _ ≤ K*S + A*W := Nat.add_le_add_left hc _
  exact (Nat.not_lt_of_ge hh) hl

theorem group_density (hp : PolicyCorrect) {p : ℕ} (w : GridReduction p)
    (g : ↥selectedGroups) (hp0 : p = budgetP) :
    (∑ x : Fin (2^(p-(rowFor g).b)),
      rowCount p (rowFor g).b g w.classify (w.layout g) x) * budgetScale ≤
      2^p * (rowFor g).cost := by
  classical
  subst p
  have hr := weights_arithmetic (rowFor g) (rowFor_valid hp g)
  rcases hr with ⟨ht, hD, hm, hb0, hb, hbp, hr⟩
  have ha : ∀ x, rowCount budgetP (rowFor g).b g w.classify (w.layout g) x ≤
      2^((rowFor g).b) := by
    intro x
    unfold rowCount
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by simp)
  have hc := slice_double_count
    (P := fun x i => w.classify (w.layout g (x,i)) = some g)
    (w.records g)
  exact occupancy_bound hb (Nat.le_of_lt hbp) ht hr
    (rowCount budgetP (rowFor g).b g w.classify (w.layout g)) ha hc

theorem grid_cost_bound (hp : PolicyCorrect) {p : ℕ} (w : GridReduction p) (hp0 : p = budgetP) :
    (∑ g : ↥selectedGroups, ∑ x : Fin (2^(p-(rowFor g).b)),
      rowCount p (rowFor g).b g w.classify (w.layout g) x) * budgetScale ≤
      2^p * budgetW := by
  classical
  calc
    _ = ∑ g : ↥selectedGroups,
        (∑ x : Fin (2^(p-(rowFor g).b)),
          rowCount p (rowFor g).b g w.classify (w.layout g) x) * budgetScale := by
            rw [Finset.sum_mul]
    _ ≤ ∑ g : ↥selectedGroups, 2^p * (rowFor g).cost :=
      Finset.sum_le_sum (fun g _ => group_density hp w g hp0)
    _ = 2^p * budgetW := by rw [← Finset.mul_sum, group_cost_sum hp]

theorem grid_impossible (hp : PolicyCorrect) (w : GridReduction budgetP) : False := by
  exact budget_impossible (2^budgetP)
    (∑ g : ↥selectedGroups, ∑ x : Fin (2^(budgetP-(rowFor g).b)),
      rowCount budgetP (rowFor g).b g w.classify (w.layout g) x)
    exceptional budgetScale budgetW (count_partition w) (grid_cost_bound hp w rfl)
    final_numeric_gaps.1 (Nat.le_of_lt final_numeric_gaps.2.1)

end Graham

end

section

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

attribute [local instance] Classical.propDecidable
namespace Graham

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
  exact grid_impossible hp (w.toGridReduction hp hr)

end Graham

end

section

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
attribute [local instance] Classical.propDecidable
namespace Graham

def FramePartition.geometry {p : ℕ} (ep : p = budgetP)
    {co : WordCoordinates p} {s : ChoiceWords p}
    {χ : Vertex (after p 3) → Vertex (after p 3) → Bool}
    (w : FramePartition co s χ) (hs : StableWords co χ s) (hc : SymColor χ)
    (hn : ¬ HasMonoRect χ) (hpol : PolicyCorrect) : CellGeometry := by
  subst p
  let cell (g : ↥selectedGroups) : PolicyCell := Classical.choose (policyCell_exists g)
  have hcell (g : ↥selectedGroups) : (cell g).group = g := Classical.choose_spec (policyCell_exists g)
  have hb (g : ↥selectedGroups) : (rowFor g).b ≤ budgetP :=
    (weights_arithmetic _ (rowFor_valid_of_policy hpol g)).2.2.2.2.2.1.le
  let layout (g : ↥selectedGroups) := prefixLayout budgetP (rowFor g).b (hb g)
  let classify (x : Fin (2^budgetP)) := w.classify (vertexIndex budgetP x)
  refine ⟨classify,?_,layout,cell,hcell,?_⟩
  · have he : {x : Fin (2^budgetP) // classify x = none} ≃
        {z : Vertex budgetP // w.classify z = none} :=
      Equiv.subtypeEquiv (vertexIndex budgetP) (fun _ => Iff.rfl)
    have hw : Fintype.card {z : Vertex budgetP // w.classify z = none} ≤ exceptional := by
      simpa only [Fintype.card_subtype] using w.exceptional_bound hs hc hn
    have hh := (Fintype.card_congr he).le.trans hw
    simpa only [Fintype.card_subtype] using hh
  · intro g S hS
    let I : Fin (rowFor g).t ≃ ↥S :=
      (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hS)).symm
    let pos : {x : Fin (2^(budgetP-(rowFor g).b)) //
        ∀ i ∈ S, classify (layout g (x,i)) = some g} →
          Vertex (budgetP-(rowFor g).b) := fun x => vertexIndex _ x.val
    let lev : Fin (rowFor g).t → Vertex (rowFor g).b :=
      fun i => vertexIndex _ (I i).val
    have hpos : Function.Injective pos :=
      fun x y h => Subtype.ext ((vertexIndex _).injective h)
    have hlev : Function.Injective lev :=
      fun i j h => I.injective (Subtype.ext ((vertexIndex _).injective h))
    apply w.systems_join (Nat.sub_add_cancel (hb g)) hs hc hn g (cell g) (hcell g)
      pos lev hpos hlev
    intro x i
    have hh := x.property (I i).val (I i).property
    simpa only [classify, layout, prefixLayout_apply, pos, lev] using hh

theorem framePartition_exists {p : ℕ} (co : WordCoordinates p) (s : ChoiceWords p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (hs : StableWords co χ s) (hc : SymColor χ) (hn : ¬ HasMonoRect χ) :
    Nonempty (FramePartition co s χ) := by
  obtain ⟨b⟩ := blockBasis_exists hs
  exact ⟨⟨b, fun x => Classical.choice (prefixFrame_exists co s χ hs hc hn b x)⟩⟩

end Graham

end

section

set_option maxHeartbeats 2000000

open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham







def wordTriple {p : ℕ} {L : Fin 3 → ℕ} (x : Vertex p)
    (u : Vertex (L 0)) (v : Vertex (L 1)) (w : Vertex (L 2)) : Words p L :=
  (x, Fin.cons u (Fin.cons v (Fin.cons w (fun i => Fin.elim0 i))))

def choiceTriple {p : ℕ} (u : Fin 2 → Vertex (blockLength p 0))
    (v : Fin 4 → Vertex (blockLength p 1)) (w : Fin 4 → Vertex (blockLength p 2)) :
    ChoiceWords p :=
  Fin.cons u (Fin.cons v (Fin.cons w (fun i => Fin.elim0 i)))

theorem chosen_triple {p : ℕ} (u : Fin 2 → Vertex (blockLength p 0))
    (v : Fin 4 → Vertex (blockLength p 1)) (w : Fin 4 → Vertex (blockLength p 2))
    (x : Vertex p) (a : (i : Fin 3) → Fin (arity i)) :
    chosen (choiceTriple u v w) x a =
      wordTriple x (u (a 0)) (v (a 1)) (w (a 2)) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

/-- Backward selection of the third, second and first word blocks.
    Diagonal colours are fixed to avoid counting loops as edges. -/
theorem select_words (p : ℕ) (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (hs : SymColor χ) (hd : ∀ x, χ x x = false) :
    ∃ s : ChoiceWords p, StableWords co χ s := by
  classical
  let C (a b : BlockPoint (Vertex p) (blockLength p 0)
      (blockLength p 1) (blockLength p 2)) :=
    χ (co.assemble (wordTriple a.1 a.2.1 a.2.2.1 a.2.2.2))
      (co.assemble (wordTriple b.1 b.2.1 b.2.2.1 b.2.2.2))
  have h₀ : (Fintype.card (Vertex p × Fin 4 × Fin 4)).choose 2 < blockLength p 0 := by
    have he : Fintype.card (Vertex p × Fin 4 × Fin 4) = 16 * 2^p := by
      simp [Vertex, Fintype.card_prod, Fintype.card_fun]; ring
    rw [he]
    change (16 * 2^p).choose 2 < (16 * 2^p).choose 2 + 1
    omega
  have h₁ : 4 * ((Fintype.card
      (Vertex p × Vertex (blockLength p 0) × Fin 4)).choose 2) + 4 ≤ blockLength p 1 := by
    have he : Fintype.card (Vertex p × Vertex (blockLength p 0) × Fin 4) =
        4 * 2^(after p 1) := by
      simp [Vertex, Fintype.card_prod, Fintype.card_fun, after, blockLength, pow_add]
      ring
    rw [he]
    change 4 * ((4 * 2^(after p 1)).choose 2) + 4 ≤
      blockSize 1 (after p 1)
    simp [blockSize]
  have h₂ : 4 * ((Fintype.card
      (Vertex p × Vertex (blockLength p 0) × Vertex (blockLength p 1))).choose 2) + 4 ≤
      blockLength p 2 := by
    have he : Fintype.card (Vertex p × Vertex (blockLength p 0) ×
          Vertex (blockLength p 1)) = 2^(after p 2) := by
      simp only [Vertex, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      change 2^p * (2^(blockSize 0 p) * 2^(blockSize 1 (p + blockSize 0 p))) =
        2^(p + blockSize 0 p + blockSize 1 (p + blockSize 0 p))
      simp only [pow_add]
      ring
    rw [he]
    change 4 * ((2^(after p 2)).choose 2) + 4 ≤ blockSize 2 (after p 2)
    simp [blockSize]
  obtain ⟨u,v,w,hu,hv,hw,hrv,hrw,hstab⟩ := three_block_selection C
    (fun a b => hs _ _) (fun a => hd _) h₀ h₁ h₂
  let s := choiceTriple u v w
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact ⟨⟨0, by decide⟩,⟨1, by decide⟩,⟨2, by decide⟩,⟨3, by decide⟩,hrv⟩
    · exact ⟨⟨0, by decide⟩,⟨1, by decide⟩,⟨2, by decide⟩,⟨3, by decide⟩,hrw⟩
  · intro x y a b a' b' hh
    have ha : ∀ i, Aligned (a i) (b i) (a' i) (b' i) := hh
    have he := hstab x y (a 0) (a' 0) (a 1) (a' 1) (a 2) (a' 2)
      (b 0) (b' 0) (b 1) (b' 1) (b 2) (b' 2) (ha 0) (ha 1) (ha 2)
    simpa only [s, chosen_triple] using he

/-- A finite record for every fixed t-subset of slices. The geometric
    construction maps each retained pair record to one of D possibilities. -/
structure GridSkeleton where
  classify : Fin (2^budgetP) → Option ↥selectedGroups
  exceptionalBound : (Finset.univ.filter fun x => classify x = none).card ≤ exceptional
  layout : (g : ↥selectedGroups) →
    Fin (2^(budgetP-(rowFor g).b)) × Fin (2^(rowFor g).b) ≃ Fin (2^budgetP)
  record : (g : ↥selectedGroups) → (s : Finset (Fin (2^(rowFor g).b))) →
    s.card = (rowFor g).t →
    {x : Fin (2^(budgetP-(rowFor g).b)) //
      ∀ i ∈ s, classify (layout g (x,i)) = some g} →
      PairIndex (rowFor g).t → Fin (rowFor g).D
  record_injective : ∀ g s h, Function.Injective (record g s h)

def GridSkeleton.toReduction (w : GridSkeleton) : GridReduction budgetP := by
  classical
  refine ⟨w.classify, w.exceptionalBound, w.layout, ?_⟩
  intro g s hs
  have h := position_bound (rowFor g).t (rowFor g).D
    (w.record g s hs) (w.record_injective g s hs)
  simpa [Fintype.card_subtype] using h


def GroupCollision (g : ↥selectedGroups) : Prop :=
  let t := (rowFor g).t
  match g.val.2 with
  | (.AB, a, b) => ∃ x ∈ rawBases, ∃ y ∈ rawBases,
      x.code = a ∧ y.code = b ∧ PairedCollision (rawModel x) (rawModel y) t
  | (.A, a, _) => ∃ x ∈ rawBases, x.code = a ∧ SingleCollision (rawModel x) t
  | (.B, _, b) => ∃ y ∈ rawBases, y.code = b ∧ SingleCollision (rawModel y) t


/-- The chosen group has too few available slices for a collision. -/
theorem group_collision_impossible (hp : PolicyCorrect) (hr : RawBounds)
    (g : ↥selectedGroups) : ¬ GroupCollision g := by
  classical
  intro h
  have hv := rowFor_values hp g
  rcases hg : g.val with ⟨tag,mode,a,b⟩
  cases mode with
  | AB =>
    simp only [GroupCollision, hg] at h
    obtain ⟨x,hx,y,hy,hxa,hyb,hcol⟩ := h
    have hv' : choiceValues .AB x y = some ((rowFor g).t, (rowFor g).D) := by
      simpa only [hg, ← hxa, ← hyb, groupValues, raw_find x hx, raw_find y hy,
        Option.bind_some] using hv
    cases hu : capacityFor x true with
    | none => simp [choiceValues, hu] at hv'
    | some u =>
      cases hw : capacityFor y true with
      | none => simp [choiceValues, hu, hw] at hv'
      | some v =>
        have ht : (rowFor g).t = u+v+1 := by
          have hh := hv'
          simp [choiceValues, hu, hw] at hh
          exact hh.1.symm
        exact paired_collision_impossible (hr x hx true u hu) (hr y hy true v hw)
          (by omega : u+v < (rowFor g).t) hcol
  | A =>
    simp only [GroupCollision, hg] at h
    obtain ⟨x,hx,hxa,hcol⟩ := h
    have hv' : choiceValues .A x x = some ((rowFor g).t, (rowFor g).D) := by
      simpa only [hg, ← hxa, groupValues, raw_find x hx, Option.bind_some] using hv
    cases hu : capacityFor x true with
    | none => simp [choiceValues, hu] at hv'
    | some u =>
      cases hw : capacityFor x false with
      | none => simp [choiceValues, hu, hw] at hv'
      | some v =>
        have ht : (rowFor g).t = u+v+1 := by
          have hh := hv'
          simp [choiceValues, hu, hw] at hh
          exact hh.1.symm
        exact single_collision_impossible (hr x hx false v hw) (hr x hx true u hu)
          (by omega : v+u < (rowFor g).t) hcol
  | B =>
    simp only [GroupCollision, hg] at h
    obtain ⟨y,hy,hyb,hcol⟩ := h
    have hv' : choiceValues .B y y = some ((rowFor g).t, (rowFor g).D) := by
      simpa only [hg, ← hyb, groupValues, raw_find y hy, Option.bind_some] using hv
    cases hu : capacityFor y true with
    | none => simp [choiceValues, hu] at hv'
    | some u =>
      cases hw : capacityFor y false with
      | none => simp [choiceValues, hu, hw] at hv'
      | some v =>
        have ht : (rowFor g).t = u+v+1 := by
          have hh := hv'
          simp [choiceValues, hu, hw] at hh
          exact hh.1.symm
        exact single_collision_impossible (hr y hy false v hw) (hr y hy true u hu)
          (by omega : v+u < (rowFor g).t) hcol

/-- The geometric stage constructs records and shows that equal records
    would realize one of the mode-specific collisions. -/
structure SeparationData where
  classify : Fin (2^budgetP) → Option ↥selectedGroups
  exceptionalBound : (Finset.univ.filter fun x => classify x = none).card ≤ exceptional
  layout : (g : ↥selectedGroups) →
    Fin (2^(budgetP-(rowFor g).b)) × Fin (2^(rowFor g).b) ≃ Fin (2^budgetP)
  trace : (g : ↥selectedGroups) → (s : Finset (Fin (2^(rowFor g).b))) →
    s.card = (rowFor g).t →
    {x : Fin (2^(budgetP-(rowFor g).b)) //
      ∀ i ∈ s, classify (layout g (x,i)) = some g} →
      PairIndex (rowFor g).t → Fin (rowFor g).D
  collision : ∀ g s hs x y, x ≠ y → trace g s hs x = trace g s hs y →
    GroupCollision g

def SeparationData.toSkeleton (w : SeparationData)
    (hp : PolicyCorrect) (hr : RawBounds) : GridSkeleton where
  classify := w.classify
  exceptionalBound := w.exceptionalBound
  layout := w.layout
  record := w.trace
  record_injective := by
    intro g s hs x y h
    by_contra hn
    exact group_collision_impossible hp hr g (w.collision g s hs x y hn h)

/-- Construct the two tail cubes, the raw-type partition, the per-group
    horizontal/slice layouts, and the projected records. See HANDOFF_ZH.md
    for the individual geometric obligations. -/
theorem separation_of_selection
    (co : WordCoordinates budgetP)
    (χ : Vertex (after budgetP 3) → Vertex (after budgetP 3) → Bool)
    (hs : SymColor χ) (hf : ¬ HasMonoRect χ)
    (s : ChoiceWords budgetP) (hsel : StableWords co χ s)
    (hpol : PolicyCorrect) (hraw : RawBounds) :
    Nonempty SeparationData := by
  obtain ⟨w⟩ := framePartition_exists co s χ hsel hs hf
  exact (no_cellGeometry hpol hraw ⟨w.geometry rfl hsel hs hf hpol⟩).elim

theorem forces_after_of (hpol : PolicyCorrect) (hr : RawBounds) : Forces (after budgetP 3) := by
  classical
  intro χ hs
  by_contra hn
  have hf : ¬ HasMonoRect χ :=
    fun h => hn ((monoPlane_iff_monoRect hs).2 h)
  let χ₀ : Vertex (after budgetP 3) → Vertex (after budgetP 3) → Bool :=
    fun x y => if x = y then false else χ x y
  have hs₀ : SymColor χ₀ := by
    intro x y
    by_cases h : x = y
    · subst y; rfl
    · simp [χ₀, h, Ne.symm h, hs x y]
  have hd₀ : ∀ x, χ₀ x x = false := by intro x; simp [χ₀]
  have he₀ : ∀ x y, x ≠ y → χ₀ x y = χ x y := by
    intro x y h
    simp [χ₀, h]
  have hf₀ : ¬ HasMonoRect χ₀ := by
    rintro ⟨a,b,c,d,hr,hm⟩
    apply hf
    refine ⟨a,b,c,d,hr,?_⟩
    simpa only [Mono, he₀ _ _ hr.1, he₀ _ _ hr.2.1, he₀ _ _ hr.2.2.1,
      he₀ _ _ hr.2.2.2.1, he₀ _ _ hr.2.2.2.2.1, he₀ _ _ hr.2.2.2.2.2.1] using hm
  obtain ⟨co⟩ := wordCoordinates_exist budgetP
  obtain ⟨s, hsel⟩ := select_words budgetP co χ₀ hs₀ hd₀
  obtain ⟨w⟩ := separation_of_selection co χ₀ hs₀ hf₀ s hsel hpol hr
  exact (grid_impossible hpol (w.toSkeleton hpol hr).toReduction).elim

theorem nstar_le_after (hpol : PolicyCorrect) (hr : RawBounds) : Nstar ≤ after budgetP 3 := by
  unfold Nstar
  exact Nat.sInf_le (forces_after_of hpol hr)

theorem nstar_tower_bound (hpol : PolicyCorrect) (hr : RawBounds) : Nstar < tower 3 34952 := by
  have h := after_tower budgetP (by decide : 1 ≤ budgetP)
  have he : 2*budgetP+8 = 34952 := rfl
  rw [he] at h
  exact lt_of_le_of_lt (nstar_le_after hpol hr) h

theorem nstar_real_tower_bound_of (hpol : PolicyCorrect) (hr : RawBounds) : (Nstar : ℝ) < realTower 4 (151/10) := by
  have h : (Nstar : ℝ) < (tower 3 34952 : ℝ) := by
    exact_mod_cast (nstar_tower_bound hpol hr)
  exact h.trans tower_real_gap

end Graham

end

end
