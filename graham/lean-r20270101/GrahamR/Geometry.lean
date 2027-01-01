import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Geometry and affine-dependence proofs adapted from the repository's
-- GrahamLean checkpoint, commit e3bcff9a9cb99f832aac3139898fc66566219e6d.
set_option maxHeartbeats 4000000
noncomputable section
namespace GrahamR

abbrev Vertex (n : ℕ) := Fin n → Bool

def bitZ (b : Bool) : ℤ := if b then 1 else 0

def Rect {n : ℕ} (a b c d : Vertex n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ∀ i, bitZ (a i) + bitZ (b i) = bitZ (c i) + bitZ (d i)

def Mono {V : Type*} (χ : V → V → Bool) (a b c d : V) : Prop :=
  χ a b = χ a c ∧ χ a b = χ a d ∧ χ a b = χ b c ∧
  χ a b = χ b d ∧ χ a b = χ c d

def SymColor {V : Type*} (χ : V → V → Bool) : Prop :=
  ∀ a b, χ a b = χ b a

/-- Affine dependence in real coordinates is coplanarity of four points. -/
def Coplanar {n : ℕ} (a b c d : Vertex n) : Prop :=
  ∃ u v w z : ℝ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) ∧
    u + v + w + z = 0 ∧
    ∀ i, u * (bitZ (a i) : ℝ) + v * (bitZ (b i) : ℝ) +
      w * (bitZ (c i) : ℝ) + z * (bitZ (d i) : ℝ) = 0

def HasMonoRect {n : ℕ} (χ : Vertex n → Vertex n → Bool) : Prop :=
  ∃ a b c d, Rect a b c d ∧ Mono χ a b c d

def HasMonoPlane {n : ℕ} (χ : Vertex n → Vertex n → Bool) : Prop :=
  ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    Coplanar a b c d ∧ Mono χ a b c d

/-- Affine dependence of four distinct cube vertices gives a rectangle,
    after a permutation. -/
def realBit (b : Bool) : ℝ := (bitZ b : ℝ)

theorem realBit_injective : Function.Injective realBit := by
  intro a b h
  cases a <;> cases b <;> norm_num [realBit, bitZ] at *

theorem three_bits {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : u+v+w=0) (a b c : Bool)
    (he : u*realBit a + v*realBit b + w*realBit c = 0) : a=b := by
  cases a <;> cases b <;> cases c <;>
    simp [realBit, bitZ] at * <;> exfalso <;>
    first | exact hu (by linarith) | exact hv (by linarith) | exact hw (by linarith)

theorem two_affine_zero {n : ℕ} {a b : Vertex n} (hab : a ≠ b)
    {u v : ℝ} (hs : u+v=0)
    (he : ∀ i, u*realBit (a i) + v*realBit (b i) = 0) : u=0 ∧ v=0 := by
  by_cases hu : u=0
  · exact ⟨hu, by linarith⟩
  · exfalso
    apply hab
    funext i
    apply realBit_injective
    have hi := he i
    have hv : v = -u := by linarith
    rw [hv] at hi
    have hh : u*(realBit (a i)-realBit (b i))=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hu)

theorem three_affine_zero {n : ℕ} {a b c : Vertex n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {u v w : ℝ} (hs : u+v+w=0)
    (he : ∀ i, u*realBit (a i)+v*realBit (b i)+w*realBit (c i)=0) :
    u=0 ∧ v=0 ∧ w=0 := by
  by_cases hu : u=0
  · have hh := two_affine_zero hbc (show v+w=0 by linarith)
      (show ∀ i, v*realBit (b i)+w*realBit (c i)=0 by simpa [hu] using he)
    exact ⟨hu,hh⟩
  by_cases hv : v=0
  · have hh := two_affine_zero hac (show u+w=0 by linarith)
      (show ∀ i, u*realBit (a i)+w*realBit (c i)=0 by simpa [hv] using he)
    exact ⟨hh.1,hv,hh.2⟩
  by_cases hw : w=0
  · have hh := two_affine_zero hab (show u+v=0 by linarith)
      (show ∀ i, u*realBit (a i)+v*realBit (b i)=0 by simpa [hw] using he)
    exact ⟨hh.1,hh.2,hw⟩
  exfalso
  apply hab
  funext i
  exact three_bits hu hv hw hs _ _ _ (he i)

theorem three_sign_bits {u v w z : ℝ}
    (h : (0<u ∧ 0<v ∧ 0<w) ∨ (u<0 ∧ v<0 ∧ w<0))
    (hs : u+v+w+z=0) (a b c d : Bool)
    (he : u*realBit a+v*realBit b+w*realBit c+z*realBit d=0) : a=b := by
  rcases h with ⟨hu,hv,hw⟩ | ⟨hu,hv,hw⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    simp [realBit, bitZ] at * <;> exfalso <;> linarith

theorem two_two_bits {u v w z : ℝ}
    (h : (0<u ∧ 0<v ∧ w<0 ∧ z<0) ∨ (u<0 ∧ v<0 ∧ 0<w ∧ 0<z))
    (hs : u+v+w+z=0) (a b c d : Bool)
    (he : u*realBit a+v*realBit b+w*realBit c+z*realBit d=0) :
    bitZ a + bitZ b = bitZ c + bitZ d := by
  rcases h with ⟨hu,hv,hw,hz⟩ | ⟨hu,hv,hw,hz⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    simp [realBit, bitZ] at * <;> exfalso <;> linarith

theorem balanced_rectangle {n : ℕ} {a b c d : Vertex n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {u v w z : ℝ}
    (h : (0<u ∧ 0<v ∧ w<0 ∧ z<0) ∨ (u<0 ∧ v<0 ∧ 0<w ∧ 0<z))
    (hs : u+v+w+z=0)
    (he : ∀ i, u*realBit (a i)+v*realBit (b i)+w*realBit (c i)+z*realBit (d i)=0) :
    Rect a b c d :=
  ⟨hab,hac,had,hbc,hbd,hcd,fun i => two_two_bits h hs _ _ _ _ (he i)⟩

theorem coplanar_rectangle {n : ℕ} (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hp : Coplanar a b c d) :
    Rect a b c d ∨ Rect a c b d ∨ Rect a d b c := by
  obtain ⟨u,v,w,z,hn,hs,he'⟩ := hp
  have he : ∀ i, u*realBit (a i)+v*realBit (b i)+w*realBit (c i)+z*realBit (d i)=0 := he'
  have hu : u ≠ 0 := by
    intro hu
    obtain ⟨hv,hw,hz⟩ := three_affine_zero hbc hbd hcd
      (show v+w+z=0 by linarith)
      (show ∀ i, v*realBit (b i)+w*realBit (c i)+z*realBit (d i)=0 by simpa [hu] using he)
    rcases hn with hn|hn|hn|hn <;> contradiction
  have hv : v ≠ 0 := by
    intro hv
    obtain ⟨hu,hw,hz⟩ := three_affine_zero hac had hcd
      (show u+w+z=0 by linarith)
      (show ∀ i, u*realBit (a i)+w*realBit (c i)+z*realBit (d i)=0 by simpa [hv] using he)
    rcases hn with hn|hn|hn|hn <;> contradiction
  have hw : w ≠ 0 := by
    intro hw
    obtain ⟨hu,hv,hz⟩ := three_affine_zero hab had hbd
      (show u+v+z=0 by linarith)
      (show ∀ i, u*realBit (a i)+v*realBit (b i)+z*realBit (d i)=0 by simpa [hw] using he)
    rcases hn with hn|hn|hn|hn <;> contradiction
  have hz : z ≠ 0 := by
    intro hz
    obtain ⟨hu,hv,hw⟩ := three_affine_zero hab hac hbc
      (show u+v+w=0 by linarith)
      (show ∀ i, u*realBit (a i)+v*realBit (b i)+w*realBit (c i)=0 by simpa [hz] using he)
    rcases hn with hn|hn|hn|hn <;> contradiction
  have nABC : ¬ ((0<u ∧ 0<v ∧ 0<w) ∨ (u<0 ∧ v<0 ∧ w<0)) := by
    intro h
    apply hab
    funext i
    exact three_sign_bits h hs _ _ _ _ (he i)
  have nABD : ¬ ((0<u ∧ 0<v ∧ 0<z) ∨ (u<0 ∧ v<0 ∧ z<0)) := by
    intro h
    apply hab
    funext i
    exact three_sign_bits h (show u+v+z+w=0 by linarith) _ _ _ _
      (show u*realBit (a i)+v*realBit (b i)+z*realBit (d i)+w*realBit (c i)=0 by
        linarith [he i])
  have nACD : ¬ ((0<u ∧ 0<w ∧ 0<z) ∨ (u<0 ∧ w<0 ∧ z<0)) := by
    intro h
    apply hac
    funext i
    exact three_sign_bits h (show u+w+z+v=0 by linarith) _ _ _ _
      (show u*realBit (a i)+w*realBit (c i)+z*realBit (d i)+v*realBit (b i)=0 by
        linarith [he i])
  have nBCD : ¬ ((0<v ∧ 0<w ∧ 0<z) ∨ (v<0 ∧ w<0 ∧ z<0)) := by
    intro h
    apply hbc
    funext i
    exact three_sign_bits h (show v+w+z+u=0 by linarith) _ _ _ _
      (show v*realBit (b i)+w*realBit (c i)+z*realBit (d i)+u*realBit (a i)=0 by
        linarith [he i])
  rcases lt_or_gt_of_ne hu with hu|hu <;>
    rcases lt_or_gt_of_ne hv with hv|hv <;>
    rcases lt_or_gt_of_ne hw with hw|hw <;>
    rcases lt_or_gt_of_ne hz with hz|hz
  all_goals
    first
    | exfalso; apply nABC; first
      | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    | exfalso; apply nABD; first
      | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    | exfalso; apply nACD; first
      | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    | exfalso; apply nBCD; first
      | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inl (balanced_rectangle hab hac had hbc hbd hcd
        (by first
          | exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
          | exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩) hs he)
    | right; left
      apply balanced_rectangle hac hab had (Ne.symm hbc) hcd hbd
        (u := u) (v := w) (w := v) (z := z)
      · first
        | exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
      · linarith
      · intro i; linarith [he i]
    | right; right
      apply balanced_rectangle had hab hac (Ne.symm hbd) (Ne.symm hcd) hbc
        (u := u) (v := z) (w := v) (z := w)
      · first
        | exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
      · linarith
      · intro i; linarith [he i]


theorem rectangle_coplanar {n : ℕ} {a b c d : Vertex n}
    (h : Rect a b c d) : Coplanar a b c d := by
  refine ⟨1, 1, -1, -1, by norm_num, by norm_num, ?_⟩
  intro i
  have hi : (bitZ (a i) : ℝ) + bitZ (b i) = bitZ (c i) + bitZ (d i) := by
    exact_mod_cast h.2.2.2.2.2.2 i
  linarith

theorem monoPlane_iff_monoRect {n : ℕ}
    {χ : Vertex n → Vertex n → Bool} (hs : SymColor χ) :
    HasMonoPlane χ ↔ HasMonoRect χ := by
  constructor
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hp, hm⟩
    have hs' : ∀ x y, χ x y = χ y x := hs
    rcases coplanar_rectangle a b c d hab hac had hbc hbd hcd hp with h | h | h
    · exact ⟨a, b, c, d, h, hm⟩
    · refine ⟨a, c, b, d, h, ?_⟩
      unfold Mono at *
      grind
    · refine ⟨a, d, b, c, h, ?_⟩
      unfold Mono at *
      grind
  · rintro ⟨a, b, c, d, hr, hm⟩
    exact ⟨a, b, c, d, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, rectangle_coplanar hr, hm⟩

def Forces (n : ℕ) : Prop :=
  ∀ χ : Vertex n → Vertex n → Bool, SymColor χ → HasMonoPlane χ

def Nstar : ℕ := sInf {n : ℕ | Forces n}

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => 2 ^ tower k x

end GrahamR
