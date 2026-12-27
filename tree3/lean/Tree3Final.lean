import Tree3Progress
import Tree3Path3Bound
import Tree3F111Bound
import Tree3F022Finish
import Tree3F122Bound

/-! Unconditional weak tree(3) exact value. -/
namespace WeakTree3

theorem weak_tree3_exact : ClaimedValue 844424930131960 :=
  exact_of_v11_four_remaining
    Path3Case.firstBound_path3
    F111Case.firstBound_f111
    starPairBound_f022
    starForkThirdBound_f122

end WeakTree3
