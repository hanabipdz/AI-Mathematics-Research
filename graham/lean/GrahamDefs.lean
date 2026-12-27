import Mathlib

/-! Definitions for Graham's geometric Ramsey problem on the binary cube. -/
namespace Graham

/-- Vertices of the `n`-dimensional binary cube `{0,1}^n`. -/
abbrev Q (n : Nat) := Fin n → Bool

/-- Coordinate embedding of a cube vertex into `ℝ^n`. -/
def coord {n : Nat} (x : Q n) (i : Fin n) : ℝ :=
  if x i then 1 else 0

/-- Four cube vertices are coplanar when their three difference vectors are
linearly dependent in `ℝ^n`.  This is equivalent to lying in a common affine
plane (for four distinct points in Euclidean space). -/
def Coplanar4 {n : Nat} (x0 x1 x2 x3 : Q n) : Prop :=
  ∃ r s t : ℝ, (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) ∧
    ∀ i : Fin n,
      r * (coord x1 i - coord x0 i)
        + s * (coord x2 i - coord x0 i)
        + t * (coord x3 i - coord x0 i) = 0

/-- A red/blue colouring of the complete graph on `Q n`.  Diagonal values are
ignored, so symmetry is all that is required. -/
structure EdgeColoring (n : Nat) where
  color : Q n → Q n → Bool
  symm : ∀ x y, color x y = color y x

/-- The four vertices `pts 0, …, pts 3` are distinct. -/
def Distinct4 {n : Nat} (pts : Fin 4 → Q n) : Prop :=
  ∀ i j : Fin 4, pts i = pts j → i = j

/-- All six edges on `pts` have the same colour `b`. -/
def Mono4 {n : Nat} (c : EdgeColoring n) (pts : Fin 4 → Q n) (b : Bool) : Prop :=
  ∀ i j : Fin 4, i ≠ j → c.color (pts i) (pts j) = b

/-- A monochromatic coplanar `K₄` in a cube edge colouring. -/
def HasMonoCoplanarK4 {n : Nat} (c : EdgeColoring n) : Prop :=
  ∃ (pts : Fin 4 → Q n) (b : Bool),
    Distinct4 pts ∧ Coplanar4 (pts 0) (pts 1) (pts 2) (pts 3) ∧ Mono4 c pts b

/-- `ForcesMono n` is the assertion that every red/blue colouring of the
complete graph on `Q n` has a monochromatic coplanar `K₄`. -/
def ForcesMono (n : Nat) : Prop :=
  ∀ c : EdgeColoring n, HasMonoCoplanarK4 c

/-- Direction vectors in `{-1,0,1}^n` represented by sign-normalised vectors
(first nonzero coordinate `+1`), i.e. unsigned directions. -/
def firstNonzeroPositive {n : Nat} (v : Fin n → Int) : Prop :=
  ∃ i : Fin n, v i ≠ 0 ∧
    (∀ j : Fin n, j.val < i.val → v j = 0) ∧ 0 < v i

end Graham
