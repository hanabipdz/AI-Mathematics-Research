import Graham.ProjectionValues
import Graham.Data.Bases

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

def compactTable (bs : List BaseData) :=
  bs.map (fun b => (b.g, b.covers.map (fun c => (c.bit,c.bound))))

def compactLookup (t : List (ℕ × List (Bool × ℕ))) (g : ℕ) (e : Bool) : Option ℕ := do
  let b ← t.find? (fun b => b.1 == g)
  let c ← b.2.find? (fun c => c.1 == e)
  return c.2

theorem compactTable_spec (bs : List BaseData) (g : ℕ) (e : Bool) (m : ℕ)
    (h : compactLookup (compactTable bs) g e = some m) :
    ∃ b ∈ bs, b.g = g ∧ ∃ c ∈ b.covers, c.bit = e ∧ c.bound = m := by
  cases hb : bs.find? (fun b => b.g == g) with
  | none => simp [compactLookup, compactTable, List.find?_map, Function.comp_def, hb] at h
  | some b =>
    cases hc : b.covers.find? (fun c => c.bit == e) with
    | none =>
      simp [compactLookup, compactTable, List.find?_map, Function.comp_def, hb, hc] at h
    | some c =>
      have hbg : b.g = g := by simpa using List.find?_some hb
      have hce : c.bit = e := by simpa using List.find?_some hc
      have hcm : c.bound = m := by
        simpa [compactLookup, compactTable, List.find?_map, Function.comp_def, hb, hc] using h
      exact ⟨b,List.mem_of_find?_eq_some hb,hbg,c,List.mem_of_find?_eq_some hc,hce,hcm⟩

private theorem summary1130 : (rep1130.g, rep1130.covers.map (fun c => (c.bit,c.bound))) = (1130, [(true, 13)]) := by rfl
private theorem summary1146 : (rep1146.g, rep1146.covers.map (fun c => (c.bit,c.bound))) = (1146, [(true, 11)]) := by rfl
private theorem summary1240 : (rep1240.g, rep1240.covers.map (fun c => (c.bit,c.bound))) = (1240, [(true, 21)]) := by rfl
private theorem summary1241 : (rep1241.g, rep1241.covers.map (fun c => (c.bit,c.bound))) = (1241, [(true, 10)]) := by rfl
private theorem summary1273 : (rep1273.g, rep1273.covers.map (fun c => (c.bit,c.bound))) = (1273, [(true, 9)]) := by rfl
private theorem summary1424 : (rep1424.g, rep1424.covers.map (fun c => (c.bit,c.bound))) = (1424, [(true, 29)]) := by rfl
private theorem summary1430 : (rep1430.g, rep1430.covers.map (fun c => (c.bit,c.bound))) = (1430, [(true, 8)]) := by rfl
private theorem summary1488 : (rep1488.g, rep1488.covers.map (fun c => (c.bit,c.bound))) = (1488, [(true, 13)]) := by rfl
private theorem summary1489 : (rep1489.g, rep1489.covers.map (fun c => (c.bit,c.bound))) = (1489, [(true, 10)]) := by rfl
private theorem summary1494 : (rep1494.g, rep1494.covers.map (fun c => (c.bit,c.bound))) = (1494, [(true, 6)]) := by rfl
private theorem summary1055 : (rep1055.g, rep1055.covers.map (fun c => (c.bit,c.bound))) = (1055, [(true, 19), (false, 14)]) := by rfl
private theorem summary1087 : (rep1087.g, rep1087.covers.map (fun c => (c.bit,c.bound))) = (1087, [(true, 9), (false, 6)]) := by rfl
private theorem summary1114 : (rep1114.g, rep1114.covers.map (fun c => (c.bit,c.bound))) = (1114, [(true, 31), (false, 21)]) := by rfl
private theorem summary1115 : (rep1115.g, rep1115.covers.map (fun c => (c.bit,c.bound))) = (1115, [(true, 19), (false, 20)]) := by rfl
private theorem summary1567 : (rep1567.g, rep1567.covers.map (fun c => (c.bit,c.bound))) = (1567, [(true, 22), (false, 25)]) := by rfl
private theorem summary1581 : (rep1581.g, rep1581.covers.map (fun c => (c.bit,c.bound))) = (1581, [(true, 12), (false, 15)]) := by rfl
private theorem summary1135 : (rep1135.g, rep1135.covers.map (fun c => (c.bit,c.bound))) = (1135, [(true, 13), (false, 13)]) := by rfl
private theorem summary1147 : (rep1147.g, rep1147.covers.map (fun c => (c.bit,c.bound))) = (1147, [(true, 10), (false, 13)]) := by rfl
private theorem summary1215 : (rep1215.g, rep1215.covers.map (fun c => (c.bit,c.bound))) = (1215, [(true, 15), (false, 12)]) := by rfl
private theorem summary1257 : (rep1257.g, rep1257.covers.map (fun c => (c.bit,c.bound))) = (1257, [(true, 18), (false, 23)]) := by rfl
private theorem summary1259 : (rep1259.g, rep1259.covers.map (fun c => (c.bit,c.bound))) = (1259, [(true, 12), (false, 26)]) := by rfl
private theorem summary1363 : (rep1363.g, rep1363.covers.map (fun c => (c.bit,c.bound))) = (1363, [(true, 12), (false, 49)]) := by rfl
private theorem summary1822 : (rep1822.g, rep1822.covers.map (fun c => (c.bit,c.bound))) = (1822, [(true, 12), (false, 41)]) := by rfl
private theorem summary1371 : (rep1371.g, rep1371.covers.map (fun c => (c.bit,c.bound))) = (1371, [(true, 15), (false, 36)]) := by rfl
private theorem summary1391 : (rep1391.g, rep1391.covers.map (fun c => (c.bit,c.bound))) = (1391, [(true, 15), (false, 37)]) := by rfl
private theorem summary1844 : (rep1844.g, rep1844.covers.map (fun c => (c.bit,c.bound))) = (1844, [(true, 18), (false, 42)]) := by rfl
private theorem summary1725 : (rep1725.g, rep1725.covers.map (fun c => (c.bit,c.bound))) = (1725, [(true, 6), (false, 20)]) := by rfl
private theorem summary1276 : (rep1276.g, rep1276.covers.map (fun c => (c.bit,c.bound))) = (1276, [(true, 8), (false, 30)]) := by rfl
private theorem summary1399 : (rep1399.g, rep1399.covers.map (fun c => (c.bit,c.bound))) = (1399, [(true, 8), (false, 28)]) := by rfl
private theorem summary1407 : (rep1407.g, rep1407.covers.map (fun c => (c.bit,c.bound))) = (1407, [(true, 15), (false, 23)]) := by rfl
private theorem summary1428 : (rep1428.g, rep1428.covers.map (fun c => (c.bit,c.bound))) = (1428, [(true, 14), (false, 53)]) := by rfl
private theorem summary1436 : (rep1436.g, rep1436.covers.map (fun c => (c.bit,c.bound))) = (1436, [(true, 6), (false, 27)]) := by rfl
private theorem summary1641 : (rep1641.g, rep1641.covers.map (fun c => (c.bit,c.bound))) = (1641, [(true, 9), (false, 26)]) := by rfl
private theorem summary1645 : (rep1645.g, rep1645.covers.map (fun c => (c.bit,c.bound))) = (1645, [(true, 4), (false, 17)]) := by rfl
private theorem summary1647 : (rep1647.g, rep1647.covers.map (fun c => (c.bit,c.bound))) = (1647, [(true, 7), (false, 20)]) := by rfl
private theorem summary1940 : (rep1940.g, rep1940.covers.map (fun c => (c.bit,c.bound))) = (1940, [(true, 8), (false, 66)]) := by rfl
private theorem summary1900 : (rep1900.g, rep1900.covers.map (fun c => (c.bit,c.bound))) = (1900, [(true, 4), (false, 31)]) := by rfl
private theorem summary1766 : (rep1766.g, rep1766.covers.map (fun c => (c.bit,c.bound))) = (1766, [(true, 14), (false, 70)]) := by rfl
private theorem summary1495 : (rep1495.g, rep1495.covers.map (fun c => (c.bit,c.bound))) = (1495, [(true, 7), (false, 37)]) := by rfl
private theorem summary1941 : (rep1941.g, rep1941.covers.map (fun c => (c.bit,c.bound))) = (1941, [(true, 6), (false, 32)]) := by rfl
private theorem summary1902 : (rep1902.g, rep1902.covers.map (fun c => (c.bit,c.bound))) = (1902, [(true, 4), (false, 29)]) := by rfl
private theorem summary1775 : (rep1775.g, rep1775.covers.map (fun c => (c.bit,c.bound))) = (1775, [(true, 9), (false, 33)]) := by rfl

theorem capacityTable_compact : compactTable allBases = capacityTable := by
  simp only [compactTable, allBases, List.map_cons, List.map_nil,
    summary1130, summary1146, summary1240, summary1241, summary1273, summary1424, summary1430, summary1488, summary1489, summary1494, summary1055, summary1087, summary1114, summary1115, summary1567, summary1581, summary1135, summary1147, summary1215, summary1257, summary1259, summary1363, summary1822, summary1371, summary1391, summary1844, summary1725, summary1276, summary1399, summary1407, summary1428, summary1436, summary1641, summary1645, summary1647, summary1940, summary1900, summary1766, summary1495, summary1941, summary1902, summary1775, capacityTable]

theorem capacityFor_spec_fast (a : RawBase) (e : Bool) (m : ℕ)
    (h : capacityFor a e = some m) :
    ∃ b ∈ allBases, b.g = a.representative ∧
      ∃ c ∈ b.covers, c.bit = e ∧ c.bound = m := by
  apply compactTable_spec allBases a.representative e m
  rw [capacityTable_compact]
  exact h

end Graham
