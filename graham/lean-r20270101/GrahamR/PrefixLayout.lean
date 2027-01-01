import GrahamR.SlotJoint

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def vertexFin (n : ℕ) : Fin (2^n) ≃ Vertex n :=
  (Fintype.equivFinOfCardEq (by simp [Vertex] : Fintype.card (Vertex n) = 2^n)).symm

def joinVertexEquiv (l b : ℕ) : Vertex l × Vertex b ≃ Vertex (l+b) :=
  Equiv.ofBijective (fun z => joinWords z.1 z.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(fun _ _ h => Prod.ext (joinWords_inj h).1 (joinWords_inj h).2), by
        simp only [Fintype.card_prod, Vertex, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, pow_add]⟩)

def prefixLayout (l b : ℕ) : Fin (2^l) × Fin (2^b) ≃ Vertex (l+b) :=
  (Equiv.prodCongr (vertexFin l) (vertexFin b)).trans (joinVertexEquiv l b)

theorem prefixLayout_apply (l b : ℕ) (h : Fin (2^l)) (i : Fin (2^b)) :
    prefixLayout l b (h,i) = joinWords (vertexFin l h) (vertexFin b i) := rfl

/-- A rectangular layout in a prefix cube of arbitrary dimension. -/
def prefixLayoutAt (p b : ℕ) (hb : b ≤ p) :
    Fin (2^(p-b)) × Fin (2^b) ≃ Vertex p :=
  (prefixLayout (p-b) b).trans (Equiv.cast (congrArg Vertex (Nat.sub_add_cancel hb)))

def recordPrefixLayout (p b : ℕ) (hb : b ≤ p) :
    Fin (2^(p-b)) × Fin (2^b) ≃ Fin (2^p) :=
  (prefixLayoutAt p b hb).trans (vertexFin p).symm

theorem recordPrefixLayout_vertex (p b : ℕ) (hb : b ≤ p)
    (z : Fin (2^(p-b)) × Fin (2^b)) :
    vertexFin p (recordPrefixLayout p b hb z) = prefixLayoutAt p b hb z :=
  (vertexFin p).apply_symm_apply _

end
end GrahamR
