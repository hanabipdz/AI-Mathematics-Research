import GrahamR.Geometry
import GrahamR.Counting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

namespace GrahamR
open scoped BigOperators
set_option maxHeartbeats 4000000

/-- There are at least n minus the number of colours equal-colour pairs. -/
theorem size_le_choose_two_add_one (n : ℕ) : n ≤ n.choose 2 + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n+1 ≤ (n+1).choose (1+1)+1
    rw [choose_step, Nat.choose_one_right]
    omega

abbrev ColumnRecord {R K : ℕ} (g : Fin R → Fin K) :=
  (k : Fin K) × {s : Finset (Fin R) //
    s ∈ ((Finset.univ.filter fun r => g r = k).powersetCard 2)}

theorem columnRecord_card {R K : ℕ} (g : Fin R → Fin K) :
    R ≤ Fintype.card (ColumnRecord g) + K := by
  classical
  have hs : (∑ k : Fin K, (Finset.univ.filter fun r => g r = k).card) = R := by
    simpa using (Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin R)) (Finset.univ : Finset (Fin K)) g)
  have hc : Fintype.card (ColumnRecord g) =
      ∑ k : Fin K, ((Finset.univ.filter fun r => g r = k).card.choose 2) := by
    simp only [ColumnRecord, Fintype.card_sigma, Fintype.card_coe,
      Finset.card_powersetCard]
  calc
    R = ∑ k : Fin K, (Finset.univ.filter fun r => g r = k).card := hs.symm
    _ ≤ ∑ k : Fin K, ((Finset.univ.filter fun r => g r = k).card.choose 2 + 1) :=
      Finset.sum_le_sum (fun k _ => size_le_choose_two_add_one _)
    _ = Fintype.card (ColumnRecord g) + K := by
      rw [Finset.sum_add_distrib, ← hc]
      simp

/-- A q-colouring of a 2q by 2q² grid contains a monochromatic rectangle. -/
theorem grid_cube {q : ℕ} (hq : 0 < q)
    (f : Fin (2*q) → Fin (2*q^2) → Fin q) :
    ∃ a b c d, a ≠ b ∧ c ≠ d ∧
      f a c = f a d ∧ f a c = f b c ∧ f a c = f b d := by
  classical
  by_contra hn
  let recs (c : Fin (2*q^2)) := ColumnRecord (fun r => f r c)
  let target := Fin q × {s : Finset (Fin (2*q)) //
    s ∈ (Finset.univ : Finset (Fin (2*q))).powersetCard 2}
  let forget : (Σ c, recs c) → target := fun ⟨c,k,s⟩ =>
    (k, ⟨s.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp s.property).2⟩⟩)
  have hinj : Function.Injective forget := by
    rintro ⟨c,k,s⟩ ⟨d,l,t⟩ he
    have hkl : k = l := congrArg Prod.fst he
    have hst : s.val = t.val := congrArg (fun z : target => z.2.val) he
    have hcd : c = d := by
      by_contra hne
      obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp
        (Finset.mem_powersetCard.mp s.property).2
      have hac : f a c = k := (Finset.mem_filter.mp
        ((Finset.mem_powersetCard.mp s.property).1 (by rw [hs]; simp))).2
      have hbc : f b c = k := (Finset.mem_filter.mp
        ((Finset.mem_powersetCard.mp s.property).1 (by rw [hs]; simp))).2
      have had : f a d = l := (Finset.mem_filter.mp
        ((Finset.mem_powersetCard.mp t.property).1 (by rw [← hst, hs]; simp))).2
      have hbd : f b d = l := (Finset.mem_filter.mp
        ((Finset.mem_powersetCard.mp t.property).1 (by rw [← hst, hs]; simp))).2
      exact hn ⟨a,b,c,d,hab,hne, hac.trans (hkl.trans had.symm),
        hac.trans hbc.symm, hac.trans (hkl.trans hbd.symm)⟩
    subst d
    subst l
    have : s = t := Subtype.ext hst
    subst t
    rfl
  have upper := Fintype.card_le_of_injective forget hinj
  have lower (c : Fin (2*q^2)) : q ≤ Fintype.card (recs c) := by
    have hh := columnRecord_card (fun r : Fin (2*q) => f r c)
    change 2*q ≤ Fintype.card (recs c) + q at hh
    omega
  have hlo : (2*q^2)*q ≤ Fintype.card (Σ c, recs c) := by
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _c : Fin (2*q^2), q := by simp
      _ ≤ _ := Finset.sum_le_sum (fun c _ => lower c)
  have hu : Fintype.card target = q * (2*q).choose 2 := by
    simp [target, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard]
  rw [hu] at upper
  have hchoose : 2 * (2*q).choose 2 ≤ (2*q) * (2*q-1) := by
    rw [Nat.choose_two_right]
    simpa [Nat.mul_comm] using (Nat.div_mul_le_self ((2*q)*(2*q-1)) 2)
  have hh : (2*q^2)*q ≤ q * (2*q).choose 2 := hlo.trans upper
  have hq' : 2*q-1+1=2*q := by omega
  nlinarith [Nat.mul_le_mul_left q hchoose]

def joinWords {m n : ℕ} (u : Vertex m) (v : Vertex n) : Vertex (m+n) :=
  Fin.append u v

theorem joinWords_inj {m n : ℕ} {u u' : Vertex m} {v v' : Vertex n}
    (h : joinWords u v = joinWords u' v') : u = u' ∧ v = v' := by
  constructor
  · funext i
    simpa [joinWords] using congrFun h (Fin.castAdd n i)
  · funext i
    simpa only [joinWords, Fin.append_right] using congrFun h (Fin.natAdd m i)

theorem joinWords_rect {m n : ℕ} {u u' : Vertex m} {v v' : Vertex n}
    (hu : u ≠ u') (hv : v ≠ v') :
    Rect (joinWords u v) (joinWords u' v') (joinWords u v') (joinWords u' v) := by
  refine ⟨fun h => hu (joinWords_inj h).1,
    fun h => hv (joinWords_inj h).2,
    fun h => hu (joinWords_inj h).1,
    fun h => hu (joinWords_inj h).1.symm,
    fun h => hv (joinWords_inj h).2.symm,
    fun h => hu (joinWords_inj h).1, ?_⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [joinWords, Fin.append_left]
  · intro j
    simp only [joinWords, Fin.append_right]
    exact add_comm _ _

/-- The 3B+2 coordinate monochromatic rectangle lemma. -/
theorem table_rectangle (B : ℕ)
    (f : Vertex ((B+1)+(2*B+1)) → Fin (2^B)) :
    ∃ a b c d, Rect a b c d ∧ f a = f b ∧ f a = f c ∧ f a = f d := by
  classical
  have h₁ : Fintype.card (Vertex (B+1)) = 2 * 2^B := by
    simp [Vertex, pow_succ, Nat.mul_comm]
  have h₂ : Fintype.card (Vertex (2*B+1)) = 2 * (2^B)^2 := by
    simp [Vertex, pow_add, pow_mul, Nat.mul_comm]
  let e₁ : Fin (2*2^B) ≃ Vertex (B+1) := Fintype.equivOfCardEq (by simp [h₁])
  let e₂ : Fin (2*(2^B)^2) ≃ Vertex (2*B+1) := Fintype.equivOfCardEq (by simp [h₂])
  obtain ⟨a,b,c,d,hab,hcd,h1,h2,h3⟩ := grid_cube (by positivity : 0 < 2^B)
    (fun i j => f (joinWords (e₁ i) (e₂ j)))
  exact ⟨_, _, _, _, joinWords_rect (e₁.injective.ne hab) (e₂.injective.ne hcd),
    h3, h1, h2⟩

end GrahamR
