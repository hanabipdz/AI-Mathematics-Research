import Mathlib.Data.List.Dedup
import Graham.PolicyCompactBase
import Graham.PolicyCertValues.G00
import Graham.PolicyCertValues.G01
import Graham.PolicyCertValues.G02
import Graham.PolicyCertValues.G03
import Graham.PolicyCertValues.G04
import Graham.PolicyCertValues.G05
import Graham.PolicyCertValues.G06
import Graham.PolicyCertValues.G07
import Graham.PolicyCertValues.G08
import Graham.PolicyCertValues.G09
import Graham.PolicyCountLemma


set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham

def policyKeys : List GroupKey :=
  (((policy.map fun (a,b,m) => groupKey m a b).reverse).dedup).reverse

theorem policyKeys_mem (k : GroupKey) : k ∈ policyKeys ↔ k ∈ untaggedGroups := by
  simp only [policyKeys, List.mem_reverse, List.mem_dedup, untaggedGroups, List.mem_toFinset]

theorem policyKeys_nodup : policyKeys.Nodup := List.nodup_reverse.mpr (List.nodup_dedup _)

def certifiedRows : List CertifiedPolicyRow :=
  [certRows000, certRows001, certRows002, certRows003, certRows004, certRows005, certRows006, certRows007, certRows008, certRows009, certRows010, certRows011, certRows012, certRows013, certRows014, certRows015, certRows016, certRows017, certRows018, certRows019, certRows020, certRows021, certRows022, certRows023, certRows024, certRows025, certRows026, certRows027, certRows028, certRows029, certRows030, certRows031, certRows032, certRows033, certRows034, certRows035, certRows036, certRows037, certRows038, certRows039, certRows040, certRows041, certRows042, certRows043, certRows044, certRows045, certRows046, certRows047, certRows048, certRows049, certRows050, certRows051, certRows052, certRows053, certRows054, certRows055, certRows056, certRows057, certRows058, certRows059, certRows060, certRows061, certRows062, certRows063, certRows064, certRows065, certRows066, certRows067, certRows068, certRows069, certRows070, certRows071, certRows072, certRows073, certRows074, certRows075, certRows076, certRows077, certRows078, certRows079, certRows080, certRows081, certRows082, certRows083, certRows084, certRows085, certRows086, certRows087, certRows088, certRows089, certRows090].flatten

private theorem certifiedRows_values : certifiedRows.map Subtype.val = plainRows := by
  simp only [certifiedRows, plainRows, List.map_flatten, List.map_cons, List.map_nil,
    certRows000_values, certRows001_values, certRows002_values, certRows003_values, certRows004_values, certRows005_values, certRows006_values, certRows007_values, certRows008_values, certRows009_values, certRows010_values, certRows011_values, certRows012_values, certRows013_values, certRows014_values, certRows015_values, certRows016_values, certRows017_values, certRows018_values, certRows019_values, certRows020_values, certRows021_values, certRows022_values, certRows023_values, certRows024_values, certRows025_values, certRows026_values, certRows027_values, certRows028_values, certRows029_values, certRows030_values, certRows031_values, certRows032_values, certRows033_values, certRows034_values, certRows035_values, certRows036_values, certRows037_values, certRows038_values, certRows039_values, certRows040_values, certRows041_values, certRows042_values, certRows043_values, certRows044_values, certRows045_values, certRows046_values, certRows047_values, certRows048_values, certRows049_values, certRows050_values, certRows051_values, certRows052_values, certRows053_values, certRows054_values, certRows055_values, certRows056_values, certRows057_values, certRows058_values, certRows059_values, certRows060_values, certRows061_values, certRows062_values, certRows063_values, certRows064_values, certRows065_values, certRows066_values, certRows067_values, certRows068_values, certRows069_values, certRows070_values, certRows071_values, certRows072_values, certRows073_values, certRows074_values, certRows075_values, certRows076_values, certRows077_values, certRows078_values, certRows079_values, certRows080_values, certRows081_values, certRows082_values, certRows083_values, certRows084_values, certRows085_values, certRows086_values, certRows087_values, certRows088_values, certRows089_values, certRows090_values]

theorem plainRows_values (z : GroupKey × (ℕ × ℕ)) (hz : z ∈ plainRows) :
    groupValues (0,z.1) = some z.2 := by
  rw [← certifiedRows_values] at hz
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hz
  subst z
  exact v.property

theorem policyKeys_eq_rows : policyKeys = plainRows.map Prod.fst := by
  native_decide

def keyTable : List (GroupKey × Option (ℕ × ℕ)) :=
  plainRows.map fun z => (z.1, some z.2)

theorem keyTable_eq :
    keyTable = policyKeys.map (fun k => (k, groupValues (0,k))) := by
  calc
    keyTable = plainRows.map (fun z => (z.1, groupValues (0,z.1))) := by
      unfold keyTable
      apply List.map_congr_left
      intro z hz
      rw [plainRows_values z hz]
    _ = (plainRows.map Prod.fst).map (fun k => (k, groupValues (0,k))) := by
      simp only [List.map_map, Function.comp_def]
    _ = _ := by rw [policyKeys_eq_rows]

theorem keyTable_valid :
    keyTable.all (fun z => weights.any (fun r => z.2 == some (r.t,r.D))) = true := by
  native_decide

theorem keyTable_counts :
    weights.all (fun r => 72 *
      (keyTable.filter (fun z => z.2 == some (r.t,r.D))).length == r.multiplicity) = true := by
  native_decide

theorem groupValues_tag (tag : Fin 72) (k : GroupKey) :
    groupValues (tag,k) = groupValues (0,k) := rfl


end Graham
