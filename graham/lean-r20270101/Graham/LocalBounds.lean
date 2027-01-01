import Mathlib.Algebra.BigOperators.Fin
import Graham.RUP

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham

def CoverCorrect (b : BaseData) (c : Cover) : Prop :=
  0 < c.denominator ∧ c.weights.length = c.labels.length ∧
    c.bound = c.weights.sum / c.denominator ∧
    ∀ x : Profile, GoodProfile b.g x → x 26 = c.bit →
      c.denominator ≤ ∑ j : Fin c.labels.length,
        if project x c.mask ∈ c.labels.getD j.val [] then c.weights.getD j.val 0 else 0

def LocalBound (b : BaseData) (e : Bool) (m : ℕ) : Prop :=
  ∀ k : ℕ, ∀ xs : Fin k → Profile,
    (∀ i, GoodProfile b.g (xs i)) →
    (∀ i j, i < j → ∃ f : EdgeKey → Bool, Local5 b.g b.compareMask f ∧
      horizontalProfile f false = xs i ∧ horizontalProfile f true = xs j) →
    (Finset.univ.filter fun i => xs i 26 = e).card ≤ m


/-- Transfer a capacity bound along a map of profile configurations. -/
theorem localBound_pullback {a b : BaseData} {e : Bool} {m : ℕ}
    (φ : Profile → Profile)
    (hg : ∀ x, GoodProfile a.g x → GoodProfile b.g (φ x))
    (hp : ∀ x y,
      (∃ f : EdgeKey → Bool, Local5 a.g a.compareMask f ∧
        horizontalProfile f false = x ∧ horizontalProfile f true = y) →
      ∃ f : EdgeKey → Bool, Local5 b.g b.compareMask f ∧
        horizontalProfile f false = φ x ∧ horizontalProfile f true = φ y)
    (he : ∀ x, φ x 26 = x 26) (hb : LocalBound b e m) :
    LocalBound a e m := by
  classical
  intro t xs hx hpair
  have hh := hb t (φ ∘ xs) (fun i => hg _ (hx i))
    (fun i j hij => hp _ _ (hpair i j hij))
  have hf : (Finset.univ.filter fun i => (φ ∘ xs) i 26 = e) =
      (Finset.univ.filter fun i => xs i 26 = e) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, he]
  rwa [hf] at hh

theorem sum_getD (l : List ℕ) (n : ℕ) (hn : n = l.length) :
    (∑ i : Fin n, l.getD i.val 0) = l.sum := by
  subst n
  rw [← List.sum_ofFn]
  congr 1
  simpa only [List.getD_eq_getElem _ _ (Fin.isLt _)] using List.ofFn_getElem l

theorem localBound_of_noDouble {b : BaseData} {c : Cover}
    (hc : CoverCorrect b c)
    (hn : ∀ j : Fin c.labels.length, NoDouble b c j.val) :
    LocalBound b c.bit c.bound := by
  classical
  intro t xs hxs hpair
  let I : Finset (Fin t) := Finset.univ.filter fun i => xs i 26 = c.bit
  let P (i : Fin t) (j : Fin c.labels.length) :=
    project (xs i) c.mask ∈ c.labels.getD j.val []
  have hsingle (j : Fin c.labels.length) :
      (I.filter fun i => P i j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi k hk
    have hi' := Finset.mem_filter.mp hi
    have hk' := Finset.mem_filter.mp hk
    have hic : xs i 26 = c.bit := (Finset.mem_filter.mp hi'.1).2
    have hkc : xs k 26 = c.bit := (Finset.mem_filter.mp hk'.1).2
    rcases lt_trichotomy i k with hil|he|hki
    · obtain ⟨f,hf,h0,h1⟩ := hpair i k hil
      exact (hn j f hf (by simpa [h0] using hic) (by simpa [h1] using hkc)
        (by simpa [h0, P] using hi'.2) (by simpa [h1, P] using hk'.2)).elim
    · exact he
    · obtain ⟨f,hf,h0,h1⟩ := hpair k i hki
      exact (hn j f hf (by simpa [h0] using hkc) (by simpa [h1] using hic)
        (by simpa [h0, P] using hk'.2) (by simpa [h1, P] using hi'.2)).elim
  have hrow (i : Fin t) (hi : i ∈ I) : c.denominator ≤
      ∑ j : Fin c.labels.length, if P i j then c.weights.getD j.val 0 else 0 := by
    exact hc.2.2.2 (xs i) (hxs i) (Finset.mem_filter.mp hi).2
  have hcol (j : Fin c.labels.length) :
      (∑ i ∈ I, if P i j then c.weights.getD j.val 0 else 0) ≤ c.weights.getD j.val 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hh := hsingle j
    exact (Nat.mul_le_mul_right _ hh).trans_eq (by simp)
  have htotal : I.card * c.denominator ≤ c.weights.sum := calc
    I.card * c.denominator = ∑ _i ∈ I, c.denominator := by simp
    _ ≤ ∑ i ∈ I, ∑ j : Fin c.labels.length,
          if P i j then c.weights.getD j.val 0 else 0 :=
      Finset.sum_le_sum (fun i hi => hrow i hi)
    _ = ∑ j : Fin c.labels.length, ∑ i ∈ I,
          if P i j then c.weights.getD j.val 0 else 0 := Finset.sum_comm
    _ ≤ ∑ j : Fin c.labels.length, c.weights.getD j.val 0 :=
      Finset.sum_le_sum (fun j _ => hcol j)
    _ = c.weights.sum := sum_getD _ _ hc.2.1.symm
  change I.card ≤ c.bound
  rw [hc.2.2.1]
  exact (Nat.le_div_iff_mul_le hc.1).2 htotal



end Graham
