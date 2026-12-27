import Tree3Mixed
import Tree3ProofTools

/-! Reusable bridges from concrete tree suffixes to the Mixed certificate bound. -/
set_option maxHeartbeats 4000000
namespace WeakTree3

theorem suffix_mixed_bound {n t B : Nat} {mins chains : List Nat} {cert : List Entry}
    (hc : closed mins cert B = true) (hi : covers cert (initial mins chains) t = true)
    (seq : Fin n → RootedTree) (hb : BudgetBad t seq)
    (enc : Fin n → Mixed.Item)
    (hcost : ∀ i, (enc i).cost ≤ t + i.val)
    (hemb : ∀ i j, i < j → (enc i).le (enc j) → Embeds (seq i) (seq j))
    (hall : ∀ i, (enc i).Allowed mins (initial mins chains)) :
    t + n ≤ B := by
  classical
  let xs := List.ofFn enc
  have hf : Mixed.Fits t xs := by
    apply Mixed.fits_ofFn
    intro i
    exact hcost i
  have hbad : Mixed.Bad xs := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    exact hb.2 i j hij (hemb i j hij hle)
  have hall' : ∀ x ∈ xs, x.Allowed mins (initial mins chains) := by
    change ∀ x ∈ List.ofFn enc, x.Allowed mins (initial mins chains)
    rw [List.forall_mem_ofFn_iff]
    intro i
    exact hall i
  have hh := Mixed.certificate_bound mins chains t B cert hc hi xs hf hbad hall'
  simpa [xs] using hh

end WeakTree3
