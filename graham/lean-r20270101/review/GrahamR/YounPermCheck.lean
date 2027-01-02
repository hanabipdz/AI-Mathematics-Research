import GrahamR.YounCheck
import GrahamR.YounPermFinite
namespace GrahamR.Youn2026
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem permV_inj (j : Fin 5) : Function.Injective (permV j) := by
  intro x y h
  funext i
  obtain ⟨k, hk⟩ := (gen_bij j).2 i
  simpa only [permV, hk] using congrFun h k

theorem L_perm (j : Fin 5) (x : Vertex 13) : L (permV j x) = permV j (L x) := by
  have h := (gen_valid j (encode x)).1
  simpa only [GenValid, decode_encode, L, ell] using h

theorem S_perm (j : Fin 5) (x : Vertex 13) : S (permV j x) = S x := by
  have h := (gen_valid j (encode x)).2
  simpa only [GenValid, decode_encode, S, sign] using congrArg (fun n : ℕ => n == 1) h

end GrahamR.Youn2026
