import Graham.StatsFastBase
import Graham.Data.Raw
import Graham.Data.Policy
import Graham.Data.Weights

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace Graham

def storedJoint (a b : StoredStats) : ℕ :=
  let aa := a.left.toArray
  let bb := b.right.toArray
  ∑ i : Fin 512, aa.getD i.val 0 * bb.getD i.val 0

theorem storedJoint_eq {a b : RawBase} {u v : StoredStats}
    (ha : StatsCorrect a u) (hb : StatsCorrect b v) :
    storedJoint u v = joint a b := by
  unfold storedJoint joint
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ := ha.2 false i
  have h₂ := hb.2 true i
  simpa only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_toArray, StoredStats.count, StoredStats.hist, Bool.false_eq_true,
    ↓reduceIte] using congrArg₂ (· * ·) h₁ h₂

theorem groupValues_AB_of {a b : RawBase} {u v : StoredStats} {x y d : ℕ}
    (ha : rawBases.find? (fun z => z.code == a.code) = some a)
    (hb : rawBases.find? (fun z => z.code == b.code) = some b)
    (hx : capacityFor a true = some x) (hy : capacityFor b true = some y)
    (hu : StatsCorrect a u) (hv : StatsCorrect b v) (hd : storedJoint u v = d) :
    groupValues (0, (.AB,a.code,b.code)) = some (x+y+1,d) := by
  simp [groupValues, ha, hb, choiceValues, hx, hy, ← storedJoint_eq hu hv, hd]

theorem groupValues_A_of {a : RawBase} {u : StoredStats} {x y : ℕ}
    (ha : rawBases.find? (fun z => z.code == a.code) = some a)
    (hx : capacityFor a true = some x) (hy : capacityFor a false = some y)
    (hu : StatsCorrect a u) :
    groupValues (0, (.A,a.code,0)) = some (x+y+1,u.size) := by
  simp [groupValues, ha, choiceValues, hx, hy, ← hu.1]

theorem groupValues_B_of {a : RawBase} {u : StoredStats} {x y : ℕ}
    (ha : rawBases.find? (fun z => z.code == a.code) = some a)
    (hx : capacityFor a true = some x) (hy : capacityFor a false = some y)
    (hu : StatsCorrect a u) :
    groupValues (0, (.B,0,a.code)) = some (x+y+1,u.size) := by
  simp [groupValues, ha, choiceValues, hx, hy, ← hu.1]

abbrev CertifiedPolicyRow := {z : GroupKey × (ℕ × ℕ) //
  groupValues (0,z.1) = some z.2}

end Graham
