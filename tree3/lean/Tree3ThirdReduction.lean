import Tree3GlobalReduction
import Tree3ThirdOpening

/-! Reduction of the S3,F(2,1,1) opening to seven third patterns.
The C(1,1,2) and C(2,1,1) cases use the existing row III bounds. -/
namespace WeakTree3

def StarForkThirdBound (p : Openings.ThirdPattern) : Prop :=
  ∀ (len : Nat) (seq : Fin len → RootedTree) (hb : BadSequence seq)
    (hl : 3 ≤ len), seq ⟨0,by omega⟩ = Shape.star3.tree →
    seq ⟨1,by omega⟩ = (Shape.fork 2 1 1).tree →
    seq ⟨2,by omega⟩ = p.tree → len ≤ TargetBound

theorem starForkThirdBound_c112 : StarForkThirdBound .c112 := by
  intro len seq hb hl h0 h1 h2
  apply rowIII1_prefix_bound seq hb hl
  · rw [h0]; exact embeds_refl _
  · rw [h1]; exact embeds_refl _
  · rw [h2]; exact embeds_refl _

theorem starForkThirdBound_c211 : StarForkThirdBound .c211 := by
  intro len seq hb hl h0 h1 h2
  apply rowIII2_prefix_bound seq hb hl
  · rw [h0]; exact embeds_refl _
  · rw [h1]; exact embeds_refl _
  · rw [h2]; exact embeds_refl _

theorem starForkPair_of_thirds
    (hp : StarForkThirdBound .path)
    (h131 : StarForkThirdBound .f131)
    (h122 : StarForkThirdBound .f122)
    (h041 : StarForkThirdBound .f041)
    (h032 : StarForkThirdBound .f032) :
    StarPairBound (.fork 2 1 1) := by
  intro len seq hb hl h0 h1
  by_cases h3 : 3 ≤ len
  · obtain ⟨p,hb',h0',h1',h2'⟩ := normalize_third_after_f211 hb h3 h0 h1
    cases p with
    | path => exact hp len _ hb' h3 h0' h1' h2'
    | f131 => exact h131 len _ hb' h3 h0' h1' h2'
    | f122 => exact h122 len _ hb' h3 h0' h1' h2'
    | f041 => exact h041 len _ hb' h3 h0' h1' h2'
    | f032 => exact h032 len _ hb' h3 h0' h1' h2'
    | c112 => exact starForkThirdBound_c112 len _ hb' h3 h0' h1' h2'
    | c211 => exact starForkThirdBound_c211 len _ hb' h3 h0' h1' h2'
  · unfold TargetBound
    omega

theorem exact_of_reduced_openings
    (hp : FirstBound (.path 3))
    (h111 : FirstBound (.fork 1 1 1))
    (h021 : FirstBound (.fork 0 2 1))
    (hp5 : StarPairBound (.path 4))
    (h121 : StarPairBound (.fork 1 2 1))
    (h031 : StarPairBound (.fork 0 3 1))
    (h022 : StarPairBound (.fork 0 2 2))
    (htp : StarForkThirdBound .path)
    (ht131 : StarForkThirdBound .f131)
    (ht122 : StarForkThirdBound .f122)
    (ht041 : StarForkThirdBound .f041)
    (ht032 : StarForkThirdBound .f032) :
    ClaimedValue 844424930131960 :=
  exact_of_remaining_openings hp h111 h021 hp5
    (starForkPair_of_thirds htp ht131 ht122 ht041 ht032) h121 h031 h022

end WeakTree3
