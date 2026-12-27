import Tree3TerminalArithmetic
import Tree3HeightTwo

/-! Conditional global result after the V11 reductions. -/
namespace WeakTree3

theorem starPairBound_f121 : StarPairBound (.fork 1 2 1) :=
  starPairBound_f121_of_terminal Terminal.arithmetic_bound

theorem exact_of_v11_remaining
    (hp : FirstBound (.path 3))
    (h111 : FirstBound (.fork 1 1 1))
    (h121 : StarPairBound (.fork 1 2 1))
    (h022 : StarPairBound (.fork 0 2 2))
    (ht122 : StarForkThirdBound .f122) :
    ClaimedValue 844424930131960 :=
  exact_of_reduced_openings hp h111 firstBound_f021
    starPairBound_path h121 starPairBound_f031 h022 starForkThirdBound_path
    starForkThirdBound_f131 ht122 starForkThirdBound_f041 starForkThirdBound_f032

theorem exact_of_v11_cherry_remaining
    (hp : FirstBound (.path 3))
    (h111 : FirstBound (.fork 1 1 1))
    (h022 : StarPairBound (.fork 0 2 2))
    (ht122 : StarForkThirdBound .f122)
    (hc : Terminal.CherryFirstBound) :
    ClaimedValue 844424930131960 :=
  exact_of_v11_remaining hp h111
    (starPairBound_f121_of_terminal (Terminal.arithmetic_of_cherry hc)) h022 ht122

theorem exact_of_v11_four_remaining
    (hp : FirstBound (.path 3))
    (h111 : FirstBound (.fork 1 1 1))
    (h022 : StarPairBound (.fork 0 2 2))
    (ht122 : StarForkThirdBound .f122) :
    ClaimedValue 844424930131960 :=
  exact_of_v11_remaining hp h111 starPairBound_f121 h022 ht122

end WeakTree3
