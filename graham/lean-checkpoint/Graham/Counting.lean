import Graham.PolicyProof

set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham

/-- Remaining numerical checks for the grouping and multiplicities. -/
theorem policy_weight_groups : ∀ k ∈ selectedGroups,
    ∃ r ∈ weights, groupValues k = some (r.t, r.D) := by
  sorry

theorem policy_weight_counts : ∀ r ∈ weights, (selectedGroups.filter fun k =>
    groupValues k = some (r.t, r.D)).card = r.multiplicity := by
  sorry

theorem policy_correct : PolicyCorrect :=
  ⟨policy_coverage.1, policy_coverage.2, policy_weight_groups, policy_weight_counts⟩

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

theorem rowFor_valid (g : ↥selectedGroups) : rowFor g ∈ weights :=
  rowFor_valid_of_policy policy_correct g

theorem weights_pair_nodup : (weights.map fun r => (r.t,r.D)).Nodup := by
  native_decide

theorem rowFor_eq_iff (g : ↥selectedGroups) (r : BudgetRow) (hr : r ∈ weights) :
    rowFor g = r ↔ groupValues g.val = some (r.t,r.D) := by
  constructor
  · intro he
    simpa [he] using rowFor_values policy_correct g
  · intro he
    have hh := rowFor_values policy_correct g
    rw [he] at hh
    have hp : ((rowFor g).t, (rowFor g).D) = (r.t,r.D) := Option.some.inj hh.symm
    exact List.inj_on_of_nodup_map weights_pair_nodup (rowFor_valid g) hr hp

theorem rowFor_fiber_card (r : BudgetRow) (hr : r ∈ weights) :
    (Finset.univ.filter fun g : ↥selectedGroups => rowFor g = r).card =
      r.multiplicity := by
  classical
  rw [← policy_correct.2.2.2 r hr]
  apply Finset.card_bij (fun g _ => g.val)
  · intro g hg
    exact Finset.mem_filter.mpr ⟨g.property,
      (rowFor_eq_iff g r hr).mp (Finset.mem_filter.mp hg).2⟩
  · intro a ha b hb he
    exact Subtype.ext he
  · intro k hk
    obtain ⟨hk,hv⟩ := Finset.mem_filter.mp hk
    exact ⟨⟨k,hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (rowFor_eq_iff ⟨k,hk⟩ r hr).mpr hv⟩, rfl⟩

theorem group_cost_sum : (∑ k : ↥selectedGroups, (rowFor k).cost) = budgetW := by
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
        simp [rowFor_valid g]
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
        _ = _ := by rw [Finset.sum_const, rowFor_fiber_card r hr']; simp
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

theorem group_density {p : ℕ} (w : GridReduction p)
    (g : ↥selectedGroups) (hp : p = budgetP) :
    (∑ x : Fin (2^(p-(rowFor g).b)),
      rowCount p (rowFor g).b g w.classify (w.layout g) x) * budgetScale ≤
      2^p * (rowFor g).cost := by
  classical
  subst p
  have hr := weights_arithmetic (rowFor g) (rowFor_valid g)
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

theorem grid_cost_bound {p : ℕ} (w : GridReduction p) (hp : p = budgetP) :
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
      Finset.sum_le_sum (fun g _ => group_density w g hp)
    _ = 2^p * budgetW := by rw [← Finset.mul_sum, group_cost_sum]

theorem grid_impossible (w : GridReduction budgetP) : False := by
  exact budget_impossible (2^budgetP)
    (∑ g : ↥selectedGroups, ∑ x : Fin (2^(budgetP-(rowFor g).b)),
      rowCount budgetP (rowFor g).b g w.classify (w.layout g) x)
    exceptional budgetScale budgetW (count_partition w) (grid_cost_bound w rfl)
    final_numeric_gaps.1 (Nat.le_of_lt final_numeric_gaps.2.1)

end Graham
