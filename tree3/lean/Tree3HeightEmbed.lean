import Tree3ParentMaps
import Tree3BoundTools

/-! Threshold matching for height-two trees. -/
set_option maxHeartbeats 4000000
namespace WeakTree3.RootedTree

noncomputable def degCount (T : RootedTree) (k : Nat) : Nat :=
  ((T.children T.root).filter (fun u => k ≤ (T.children u).card)).card

theorem embeds_of_threshold {S T : RootedTree}
    (hhS : ∀ v, S.parent (S.parent v) = S.root)
    (hthr : ∀ k, S.degCount k ≤ T.degCount k) : Embeds S T := by
  classical
  obtain ⟨φ, hinj, hdeg⟩ := exists_inj_threshold (S.children S.root) (T.children T.root)
    (fun u => (S.children u).card) (fun v => (T.children v).card) hthr
  exact LevelTwoMatching.embeds_of_child_map hhS φ hinj hdeg

theorem embeds_of_threshold_bounded {S T : RootedTree} {M : Nat}
    (hhS : ∀ v, S.parent (S.parent v) = S.root)
    (hmax : ∀ u ∈ S.children S.root, (S.children u).card ≤ M)
    (hthr : ∀ k, k ≤ M → S.degCount k ≤ T.degCount k) : Embeds S T := by
  apply embeds_of_threshold hhS
  intro k
  by_cases hk : k ≤ M
  · exact hthr k hk
  · have hzero : S.degCount k = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have := hmax u hu'.1
      omega
    rw [hzero]
    exact Nat.zero_le _

end WeakTree3.RootedTree
