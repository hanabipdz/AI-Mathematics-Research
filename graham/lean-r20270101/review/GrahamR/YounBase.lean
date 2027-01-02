import GrahamR.YounBaseFinite
namespace GrahamR.Youn2026
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem ell_lt (k : Fin 8192) : ell k.val < 8192 := by
  have h := (List.all_eq_true.mp bounds_ok) k.val (List.mem_range.mpr k.isLt)
  simpa [boundsCheck, ell] using h

theorem even_check (k : Fin 8192) : parity (ell k.val &&& k.val) = false := by
  have h := (List.all_eq_true.mp even_ok) k.val (List.mem_range.mpr k.isLt)
  simpa [evenCheck, ell] using h

theorem rep_pair_ok (i : Fin 192) (v : Fin 8192)
    (hu : representatives.getD i.val 0 ≠ 0) (hv : v.val ≠ 0)
    (hd : representatives.getD i.val 0 &&& v.val = 0) :
    testPair (representatives.getD i.val 0) v.val = true := by
  have h := (List.all_eq_true.mp reps_ok) i.val (List.mem_range.mpr i.isLt)
  have hh := (List.all_eq_true.mp h) v.val (List.mem_range.mpr v.isLt)
  have hh' : checkPairWith labels (representatives.getD i.val 0) v.val = true := hh
  unfold checkPairWith at hh'
  have hc : ((representatives.getD i.val 0 == 0 || v.val == 0 ||
      (representatives.getD i.val 0 &&& v.val != 0)) : Bool) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    exact ⟨⟨hu, hv⟩, hd⟩
  rw [hc] at hh'
  simp only [Bool.false_eq_true, ↓reduceIte] at hh' 
  exact hh' 
end GrahamR.Youn2026
