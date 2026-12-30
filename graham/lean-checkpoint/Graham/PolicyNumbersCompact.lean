import Graham.PolicyTableCore
import Graham.PolicyCountLemma

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham

theorem keyTable_length (r : BudgetRow) :
    (keyTable.filter (fun z => z.2 == some (r.t,r.D))).length =
      (untaggedGroups.filter (fun k => groupValues (0,k) = some (r.t,r.D))).card := by
  exact table_count_eq_card policyKeys keyTable (fun k => groupValues (0,k))
    untaggedGroups (r.t,r.D) policyKeys_nodup keyTable_eq
    (Finset.ext (fun k => by simpa only [List.mem_toFinset] using policyKeys_mem k))


theorem policy_weight_groups_proved : ∀ k ∈ selectedGroups,
    ∃ r ∈ weights, groupValues k = some (r.t,r.D) := by
  intro k hk
  have hu : k.2 ∈ untaggedGroups := (Finset.mem_product.mp hk).2
  have hm : (k.2, groupValues (0,k.2)) ∈ keyTable := by
    rw [keyTable_eq]
    exact List.mem_map.mpr ⟨k.2, (policyKeys_mem _).mpr hu, rfl⟩
  have hv := (List.all_eq_true.mp keyTable_valid) _ hm
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp hv
  refine ⟨r,hr,?_⟩
  have hh : groupValues (0,k.2) = some (r.t,r.D) := by
    simpa only [beq_iff_eq] using he
  rcases k with ⟨tag,q⟩
  exact (groupValues_tag tag q).trans hh

theorem policy_weight_counts_proved : ∀ r ∈ weights, (selectedGroups.filter fun k =>
    groupValues k = some (r.t,r.D)).card = r.multiplicity := by
  intro r hr
  have hh := (List.all_eq_true.mp keyTable_counts) r hr
  simp only [beq_iff_eq, keyTable_length] at hh
  have he : (selectedGroups.filter fun k => groupValues k = some (r.t,r.D)) =
      selectedGroups.filter (fun k => groupValues (0,k.2) = some (r.t,r.D)) := by
    ext k
    rcases k with ⟨tag,q⟩
    simp only [Finset.mem_filter, groupValues_tag]
  rw [he, tagged_filter_card (fun k => groupValues (0,k) = some (r.t,r.D))]
  exact hh

end Graham
