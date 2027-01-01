import GrahamR.ParallelSelection
import GrahamR.ParallelFiniteData

namespace GrahamR.ParallelFinite

open Graham
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The lexicographic base-three code of the oriented difference. -/
def digit (a b : Bool) : ℕ := if a = b then 1 else if a then 0 else 2

def code (a b : Vertex 6) : ℕ :=
  ∑ i : Fin 6, digit (a i) (b i) * 3^(5-i.val)

/-- Directions are identified up to simultaneous reversal. Index zero is unused. -/
def edgeId (a b : Vertex 6) : ℕ := min (code a b) (code b a) + 1

def axis (i : Fin 6) : Vertex 6 := fun j => decide (j = i)

def clauseIds (a b c d : Vertex 6) : List ℕ :=
  ([edgeId a b, edgeId a c, edgeId a d, edgeId b c, edgeId b d, edgeId c d].dedup).mergeSort

def aligned (a b c d : Vertex 6) : Prop := ∀ i, Aligned (a i) (b i) (c i) (d i)

instance (a b c d : Bool) : Decidable (Aligned a b c d) := by
  unfold Aligned
  infer_instance

instance (a b c d : Vertex 6) : Decidable (aligned a b c d) := by
  unfold aligned
  infer_instance

theorem edgeId_symm (a b : Vertex 6) : edgeId a b = edgeId b a := by
  simp [edgeId, min_comm]

theorem code_reverse : ∀ a b : Vertex 6, code a b + code b a = 728 := by
  native_decide

theorem code_digit : ∀ (a b : Vertex 6) (i : Fin 6),
    code a b / 3^(5-i.val) % 3 = digit (a i) (b i) := by
  native_decide

theorem digit_aligned : ∀ a b c d : Bool, digit a b = digit c d → Aligned a b c d := by
  decide

theorem code_aligned {a b c d : Vertex 6} (h : code a b = code c d) :
    aligned a b c d := by
  intro i
  apply digit_aligned
  rw [← code_digit a b i, ← code_digit c d i, h]

/-- Equality of the direction indices gives coordinate alignment in one
    of the two orientations. -/
theorem edgeId_aligned (a b c d : Vertex 6) (h : edgeId a b = edgeId c d) :
    aligned a b c d ∨ aligned a b d c := by
  have h₁ := code_reverse a b
  have h₂ := code_reverse c d
  unfold edgeId at h
  have hh : code a b = code c d ∨ code a b = code d c := by omega
  exact hh.imp code_aligned code_aligned

def formula : CNF :=
  codes.flatMap (fun ns => [ns.map (fun n => (n,true)), ns.map (fun n => (n,false))]) ++
    [[(122,false)],[(284,false)],[(338,false)]]

end GrahamR.ParallelFinite
