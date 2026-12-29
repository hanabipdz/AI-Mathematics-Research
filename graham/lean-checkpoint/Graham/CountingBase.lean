import Graham.Arithmetic
import Graham.BudgetTypes
import Graham.LocalBounds
import Graham.Occupancy
import Graham.Data.Bases
import Graham.Data.Raw
import Graham.Data.Policy
import Graham.Data.Weights
import Graham.AllCover
import Graham.AllSemantic
import Graham.AllLRAT
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham

theorem all_corresponds : ∀ b ∈ allBases, Corresponds b :=
  all_corresponds_proved

theorem all_cover_correct : ∀ b ∈ allBases, ∀ c ∈ b.covers, CoverCorrect b c :=
  all_cover_proved

theorem certified_local_bounds (b : BaseData) (hb : b ∈ allBases)
    (c : Cover) (hc : c ∈ b.covers) : LocalBound b c.bit c.bound := by
  apply localBound_of_noDouble (all_cover_correct b hb c hc)
  intro j
  obtain ⟨ts,ht⟩ := all_lrat_proved b hb
  exact noDouble_of_lrat (all_corresponds b hb) ht hc j

def rawId (a : RawBase) : ℕ := 1024 + a.code / 8

def trims (x : Profile) (m : ℕ) : Profile :=
  fun i => x i && m.testBit i.val

def rawProjections (a : RawBase) : Finset Profile :=
  (profiles (rawId a)).image (fun x => trims x a.mask)

def faceCount (a : RawBase) (swapped : Bool) (w : Fin 512) : ℕ :=
  ((rawProjections a).filter fun x => faceLabel x swapped = w.val).card

def joint (a b : RawBase) : ℕ :=
  ∑ w : Fin 512, faceCount a false w * faceCount b true w

def projectionSize (a : RawBase) : ℕ := (rawProjections a).card

def capacityFor (a : RawBase) (e : Bool) : Option ℕ := do
  let b ← allBases.find? (fun b => b.g == a.representative)
  let c ← b.covers.find? (fun c => c.bit == e)
  return c.bound

def eligible (a b : RawBase) : Prop :=
  (a.code.testBit 3 ≠ b.code.testBit 3) ∧
  (a.code.testBit 4 ≠ b.code.testBit 4) ∧ 0 < joint a b

def choiceValues (m : Mode) (a b : RawBase) : Option (ℕ × ℕ) := do
  match m with
  | .AB =>
    let u ← capacityFor a true
    let v ← capacityFor b true
    return (u+v+1, joint a b)
  | .A =>
    let u ← capacityFor a true
    let v ← capacityFor a false
    return (u+v+1, projectionSize a)
  | .B =>
    let u ← capacityFor b true
    let v ← capacityFor b false
    return (u+v+1, projectionSize b)

abbrev GroupKey := Mode × ℕ × ℕ

def groupKey (m : Mode) (a b : ℕ) : GroupKey :=
  match m with
  | .AB => (m, a, b)
  | .A => (m, a, 0)
  | .B => (m, 0, b)

/-- The initial colour, second edge and third transition give 72 tags. -/
abbrev TaggedGroup := Fin 72 × GroupKey

def untaggedGroups : Finset GroupKey :=
  (policy.map fun (a,b,m) => groupKey m a b).toFinset

def selectedGroups : Finset TaggedGroup :=
  (Finset.univ : Finset (Fin 72)).product untaggedGroups

def groupValues (k : TaggedGroup) : Option (ℕ × ℕ) := do
  let (m,a,b) := k.2
  match m with
  | .AB =>
    let x ← rawBases.find? (fun x => x.code == a)
    let y ← rawBases.find? (fun y => y.code == b)
    choiceValues m x y
  | .A =>
    let x ← rawBases.find? (fun x => x.code == a)
    choiceValues m x x
  | .B =>
    let y ← rawBases.find? (fun y => y.code == b)
    choiceValues m y y

/-- The table and policy are finite data. These properties express their
    intended connection to the profile sets and to the chosen grouping. -/
def PolicyCorrect : Prop :=
  (∀ a ∈ rawBases, ∀ b ∈ rawBases, eligible a b →
    ∃! m : Mode, (a.code, b.code, m) ∈ policy) ∧
  (∀ a ∈ rawBases, ∀ b ∈ rawBases, ∀ m,
    (a.code, b.code, m) ∈ policy →
      eligible a b ∧ ∃ td, choiceValues m a b = some td) ∧
  (∀ k ∈ selectedGroups, ∃ r ∈ weights, groupValues k = some (r.t, r.D)) ∧
  ∀ r ∈ weights, (selectedGroups.filter fun k =>
    groupValues k = some (r.t, r.D)).card = r.multiplicity


end Graham
