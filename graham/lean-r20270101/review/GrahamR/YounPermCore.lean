import GrahamR.YounAlgebra
namespace GrahamR.Youn2026
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def genTable : Array (Array ℕ) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12],
  #[6,0,1,2,3,4,5,7,8,9,10,11,12],
  #[0,4,1,5,2,6,3,7,8,9,10,11,12],
  #[0,1,2,3,4,5,6,9,7,8,10,11,12],
  #[0,1,2,3,4,5,6,7,8,9,12,10,11]]

def gen (j : Fin 5) (i : Fin 13) : Fin 13 :=
  ⟨((genTable.getD j.val #[]).getD i.val 0) % 13, Nat.mod_lt _ (by decide)⟩

theorem gen_bij (j : Fin 5) : Function.Bijective (gen j) := by
  have h : ∀ j : Fin 5, Function.Bijective (gen j) := by decide
  exact h j

def permV (j : Fin 5) (x : Vertex 13) : Vertex 13 := fun i => x (gen j i)

theorem permV_vx (j : Fin 5) (x y : Vertex 13) :
    permV j (vx x y) = vx (permV j x) (permV j y) := rfl

theorem permV_vz (j : Fin 5) : permV j vz = vz := rfl

theorem permV_surj (j : Fin 5) : Function.Surjective (permV j) := by
  intro x
  let e := Equiv.ofBijective (gen j) (gen_bij j)
  refine ⟨fun i => x (e.symm i), ?_⟩
  funext i
  change x (e.symm (e i)) = x i
  rw [Equiv.symm_apply_apply]

theorem dot_permV (j : Fin 5) (x y : Vertex 13) :
    dot (permV j x) (permV j y) = dot x y := by
  let e := Equiv.ofBijective (gen j) (gen_bij j)
  change (∑ i, bit (x (e i) && y (e i))) = ∑ i, bit (x i && y i)
  exact Equiv.sum_comp e (fun i => bit (x i && y i))

theorem permV_disjoint_reflect (j : Fin 5) (x y : Vertex 13)
    (h : ∀ i, (permV j x i && permV j y i) = false) :
    ∀ i, (x i && y i) = false := by
  intro i
  obtain ⟨k, hk⟩ := (gen_bij j).2 i
  simpa only [permV, hk] using h k

theorem permV_nonzero_reflect (j : Fin 5) {x : Vertex 13}
    (h : permV j x ≠ vz) : x ≠ vz := by
  intro hx
  apply h
  rw [hx, permV_vz]

end GrahamR.Youn2026
