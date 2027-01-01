import Mathlib.Combinatorics.Colex
import Graham.Geometry

noncomputable section
open scoped BigOperators
namespace Graham

abbrev Tail := Vertex 3
abbrev Direction := Fin 3 → ℤ
abbrev Profile := Fin 27 → Bool

def tailOf {n : ℕ} (hn : 3 ≤ n) (a : Vertex n) : Tail :=
  fun i => a ⟨i.val, by omega⟩

def diff (a b : Tail) : Direction := fun i => bitZ (b i) - bitZ (a i)

def normal (d : Direction) : Direction :=
  if d 0 < 0 ∨ (d 0 = 0 ∧ d 1 < 0) ∨
      (d 0 = 0 ∧ d 1 = 0 ∧ d 2 < 0) then -d else d

def triple (a b c : ℤ) : Direction :=
  fun i => if i = 0 then a else if i = 1 then b else c

-- The orders below are part of the certificate format.
-- The 27-entry order is the bit order of Source/src/finite.py.
def baseDirs : List Direction :=
  [triple 1 0 0, triple 0 1 0, triple 0 0 1,
   triple 1 1 0, triple 1 (-1) 0, triple 1 0 1,
   triple 1 0 (-1), triple 0 1 1, triple 0 1 (-1),
   triple 1 1 1, triple 1 (-1) 1, triple 1 1 (-1),
   triple 1 (-1) (-1)]

def tailDirs : List Direction :=
  [triple 1 0 0,
   triple (-1) 0 0,
   triple 0 1 0,
   triple 0 (-1) 0,
   triple 0 0 1,
   triple 0 0 (-1),
   triple 1 1 0,
   triple 1 (-1) 0,
   triple (-1) (-1) 0,
   triple (-1) 1 0,
   triple 1 0 1,
   triple 1 0 (-1),
   triple (-1) 0 (-1),
   triple (-1) 0 1,
   triple 0 1 1,
   triple 0 1 (-1),
   triple 0 (-1) (-1),
   triple 0 (-1) 1,
   triple 1 1 1,
   triple 1 (-1) 1,
   triple 1 1 (-1),
   triple 1 (-1) (-1),
   triple (-1) (-1) (-1),
   triple (-1) 1 (-1),
   triple (-1) (-1) 1,
   triple (-1) 1 1,
   triple 0 0 0]

def dirIndex (d : Direction) : ℕ :=
  tailDirs.findIdx (fun e => decide (e = d))

def baseBit (g i : ℕ) : Bool := (1 + 8 * (g-1024)).testBit i

def baseColor (g : ℕ) (d : Direction) : Bool :=
  let i := baseDirs.findIdx (fun e => decide (e = normal d))
  if i < 13 then baseBit g i else false

def profileBit (x : Profile) (d : Direction) : Bool :=
  if h : dirIndex d < 27 then x ⟨dirIndex d, h⟩ else false

def maskHas (m : ℕ) (d : Direction) : Bool := m.testBit (dirIndex d)

def project (x : Profile) (m : ℕ) : ℕ :=
  ∑ j : Fin 27, if x j && m.testBit j.val then 2 ^ j.val else 0

/-- The set of binary positions recorded by a projection. -/
def projectPositions (x : Profile) (m : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin 27 => x j && m.testBit j.val).image Fin.val

theorem project_eq_encoding (x : Profile) (m : ℕ) :
    project x m = Finset.equivBitIndices.symm (projectPositions x m) := by
  rw [Finset.equivBitIndices_symm_apply]
  unfold projectPositions
  rw [Finset.sum_image]
  · simp [project, Finset.sum_filter]
  · intro a ha b hb hab
    exact Fin.ext hab

theorem project_at {x y : Profile} {m : ℕ}
    (h : project x m = project y m) (i : Fin 27)
    (hi : m.testBit i.val = true) : x i = y i := by
  have he : projectPositions x m = projectPositions y m :=
    Finset.equivBitIndices.symm.injective
      ((project_eq_encoding x m).symm.trans (h.trans (project_eq_encoding y m)))
  have hm (z : Profile) : i.val ∈ projectPositions z m ↔ z i = true := by
    simp only [projectPositions, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Bool.and_eq_true, hi, and_true]
    constructor
    · rintro ⟨j, hj, he⟩
      have : j = i := Fin.ext he
      simpa [this, hi] using hj
    · intro hz
      exact ⟨i, ⟨hz, hi⟩, rfl⟩
  have hh : (x i = true) = (y i = true) := propext ((hm x).symm.trans (by rw [he]; exact hm y))
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem mem_bitIndices_iff (n i : ℕ) :
    i ∈ n.bitIndices ↔ n.testBit i = true := by
  induction n using Nat.binaryRec' generalizing i with
  | z => simp
  | f b n hb ih =>
    cases b
    · cases i with
      | zero => simp [Nat.bitIndices_bit_false, Nat.testBit_bit_zero]
      | succ i =>
        rw [Nat.bitIndices_bit_false, Nat.testBit_bit_succ]
        simpa using ih i
    · cases i with
      | zero => simp [Nat.bitIndices_bit_true, Nat.testBit_bit_zero]
      | succ i =>
        rw [Nat.bitIndices_bit_true, Nat.testBit_bit_succ]
        simpa using ih i

theorem project_testBit (x : Profile) (m : ℕ) (i : Fin 27) :
    (project x m).testBit i.val = (x i && m.testBit i.val) := by
  have he : Finset.equivBitIndices (project x m) = projectPositions x m := by
    rw [project_eq_encoding, Equiv.apply_symm_apply]
  have hi : i.val ∈ Finset.equivBitIndices (project x m) ↔
      x i = true ∧ m.testBit i.val = true := by
    rw [he]
    simp only [projectPositions, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨j, hj, heq⟩
      have : j = i := Fin.ext heq
      simpa [this] using hj
    · intro h
      exact ⟨i, h, rfl⟩
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset,
    mem_bitIndices_iff] at hi
  cases hx : x i <;> cases hm : m.testBit i.val <;>
    cases hp : (project x m).testBit i.val <;> simp_all

def color4 (g : ℕ) (x : Profile) (a b : Vertex 4) : Bool :=
  if a 3 = b 3 then baseColor g (diff (tailOf (by decide) a) (tailOf (by decide) b))
  else if a 3 = false then profileBit x (diff (tailOf (by decide) a) (tailOf (by decide) b))
  else profileBit x (diff (tailOf (by decide) b) (tailOf (by decide) a))

def GoodProfile (g : ℕ) (x : Profile) : Prop :=
  ∀ a b c d, Rect a b c d → ¬ Mono (color4 g x) a b c d

def profiles (g : ℕ) : Finset Profile :=
  by classical exact Finset.univ.filter (GoodProfile g)

def projected (g mask : ℕ) : Finset ℕ :=
  (profiles g).image (fun x => project x mask)

def commonFace (x : Profile) (u v : ℤ) : Bool :=
  profileBit x (triple u v 0)

/-- Swap the first two tail axes and complement the recorded colour. -/
def faceLabel (x : Profile) (swapped : Bool) : ℕ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    let u : ℤ := (i.val : ℤ) - 1
    let v : ℤ := (j.val : ℤ) - 1
    let b := if swapped then !(commonFace x v u) else commonFace x u v
    if b then 2 ^ (i.val + 3*j.val) else 0

inductive EdgeKey where
  | internal (d : Direction)
  | horizontal (d : Direction) (slice : Bool)
  | slice (d : Direction) (horizontal : Bool)
  | diagonal (p q : ℕ) (negative positive : Tail)
  deriving DecidableEq

def prefix5 (a : Vertex 5) : ℕ :=
  (if a 3 then 1 else 0) + (if a 4 then 2 else 0)

def orientedKey (mask p q : ℕ) (a b : Tail) : EdgeKey :=
  let d := diff a b
  if p = q then .internal (normal d)
  else if p / 2 = q / 2 then .horizontal d (p / 2 == 1)
  else if p % 2 = q % 2 then .slice d
    (if maskHas mask d then false else p % 2 == 1)
  else .diagonal p q (fun i => a i && !(b i)) (fun i => b i && !(a i))

def key5 (mask : ℕ) (a b : Vertex 5) : EdgeKey :=
  let p := prefix5 a
  let q := prefix5 b
  let u := tailOf (by decide : 3 ≤ 5) a
  let v := tailOf (by decide : 3 ≤ 5) b
  if p ≤ q then orientedKey mask p q u v else orientedKey mask q p v u

def color5 (mask : ℕ) (f : EdgeKey → Bool) (a b : Vertex 5) : Bool :=
  f (key5 mask a b)

def Local5 (g mask : ℕ) (f : EdgeKey → Bool) : Prop :=
  (∀ i : Fin 13, f (.internal (baseDirs.getD i.val 0)) = baseBit g i.val) ∧
  ∀ a b c d, Rect a b c d → ¬ Mono (color5 mask f) a b c d

def horizontalProfile (f : EdgeKey → Bool) (s : Bool) : Profile :=
  fun j => f (.horizontal (tailDirs.getD j.val 0) s)

theorem normal_diff_symm (u v : Tail) : normal (diff u v) = normal (diff v u) := by
  have h : ∀ u v : Tail, normal (diff u v) = normal (diff v u) := by decide
  exact h u v

theorem key5_symm (mask : ℕ) (a b : Vertex 5) :
    key5 mask a b = key5 mask b a := by
  classical
  unfold key5
  dsimp only
  by_cases h : prefix5 a = prefix5 b
  · simp [h, orientedKey, normal_diff_symm]
  · by_cases hab : prefix5 a ≤ prefix5 b
    · have hba : ¬ prefix5 b ≤ prefix5 a := by omega
      simp [hab, hba]
    · have hba : prefix5 b ≤ prefix5 a := by omega
      simp [hab, hba]

/-- The two slice-only edges must agree on the retained directions. -/
def SameSliceProjection (mask : ℕ) (f : EdgeKey → Bool) : Prop :=
  ∀ d : Direction, maskHas mask d = true →
    f (.slice d false) = f (.slice d true)

/-- Projection of an actual two-slice configuration to the source keys. -/
theorem local5_of_coloring (g mask : ℕ) (χ : Vertex 5 → Vertex 5 → Bool)
    (hs : SymColor χ)
    (hk : ∀ a b c d, key5 mask a b = key5 mask c d → χ a b = χ c d)
    (hb : ∀ i : Fin 13, ∀ a b, key5 mask a b =
      .internal (baseDirs.getD i.val 0) → χ a b = baseBit g i.val)
    (hr : ¬ HasMonoRect χ) :
    ∃ f : EdgeKey → Bool, Local5 g mask f ∧
      ∀ a b, a ≠ b → f (key5 mask a b) = χ a b := by
  classical
  let f : EdgeKey → Bool := fun k =>
    if h : ∃ a b, key5 mask a b = k then
      χ (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    else false
  have hf : ∀ a b, f (key5 mask a b) = χ a b := by
    intro a b
    have h : ∃ x y, key5 mask x y = key5 mask a b := ⟨a,b,rfl⟩
    dsimp only [f]
    rw [dif_pos h]
    exact hk _ _ _ _ (Classical.choose_spec (Classical.choose_spec h))
  have hw : ∀ i : Fin 13, ∃ a b : Vertex 5,
      key5 mask a b = .internal (baseDirs.getD i.val 0) := by
    have ht : ∀ i : Fin 13, ∃ u v : Tail,
        normal (diff u v) = baseDirs.getD i.val 0 := by decide
    let ext : Tail → Vertex 5 := fun u i =>
      if h : i.val < 3 then u ⟨i.val,h⟩ else false
    have he : ∀ u v : Tail, key5 mask (ext u) (ext v) =
        .internal (normal (diff u v)) := by
      intro u v
      have hp : ∀ w : Tail, prefix5 (ext w) = 0 := by intro w; rfl
      have hh : ∀ w : Tail, tailOf (by decide : 3 ≤ 5) (ext w) = w := by
        intro w
        funext i
        simp [tailOf, ext, i.isLt]
      simp [key5, hp, hh, orientedKey]
    intro i
    obtain ⟨u,v,huv⟩ := ht i
    exact ⟨ext u, ext v, by rw [he, huv]⟩
  refine ⟨f, ⟨?_, ?_⟩, fun a b _ => hf a b⟩
  · intro i
    obtain ⟨a,b,hab⟩ := hw i
    rw [← hab, hf]
    exact hb i a b hab
  · intro a b c d hr' hm
    apply hr
    refine ⟨a,b,c,d,hr', ?_⟩
    simpa only [Mono, color5, hf] using hm

end Graham
