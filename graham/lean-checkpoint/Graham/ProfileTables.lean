import Graham.ProfileEnumeration
import Graham.Counting

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section
namespace Graham

/-- The executable enumeration is extensionally the mathematical profile set. -/
theorem profiles_eq_enumeration (g : ℕ) :
    profiles g = (enumerateProfiles g).toFinset := by
  classical
  ext x
  simp only [profiles, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, mem_enumerateProfiles]

theorem rawProjections_eq_enumeration (a : RawBase) :
    rawProjections a = (enumerateProfiles (rawId a)).toFinset.image
      (fun x => trims x a.mask) := by
  unfold rawProjections
  rw [profiles_eq_enumeration]

end Graham
