import GrahamR.BudgetData
import GrahamR.Counting
import Mathlib.Algebra.BigOperators.Fin

namespace GrahamR
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem sum_list_get (l : List BudgetRow) (f : BudgetRow → ℕ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  simpa using (List.ofFn_get l).symm

/-- The finite data needed from geometric separation, with one coordinate
    layout for each labelled event. Parameters are kept symbolic. -/
structure GridCertificate {G : Type*} [Fintype G] (p L K : ℕ)
    (row : G → BudgetRow) where
  active : Fin (2^p) → G → Bool
  bad : Fin (2^p) → Bool
  layout : (g : G) → Fin (2^(p-(row g).b)) × Fin (2^(row g).b) ≃ Fin (2^p)
  badBound : (Finset.univ.filter fun x => bad x = true).card ≤ K
  subsetBound : ∀ g (s : Finset (Fin (2^(row g).b))), s.card = (row g).t →
    (Finset.univ.filter fun h => ∀ i ∈ s, active (layout g (h,i)) g = true).card ≤
      (row g).d ^ ((row g).t.choose 2)
  cover : ∀ x, L ≤ (if bad x then L else 0) +
    ∑ g : G, if active x g then 1 else 0

noncomputable section
attribute [local instance] Classical.propDecidable

theorem GridCertificate.impossible {G : Type*} [Fintype G] {p L K S : ℕ}
    {row : G → BudgetRow} (w : GridCertificate p L K row)
    (hr : ∀ g, RowOK p (row g)) (hs : S = scale)
    (hb : K * L * S + 2^p * (∑ g, (row g).c) < 2^p * L * S) : False := by
  classical
  subst S
  let hit (x : Fin (2^p)) (g : G) : ℕ := if w.active x g then 1 else 0
  have hcost (g : G) : scale * (∑ x, hit x g) ≤ 2^p * (row g).c := by
    let a (h : Fin (2^(p-(row g).b))) :=
      (Finset.univ.filter fun i : Fin (2^(row g).b) => w.active (w.layout g (h,i)) g = true).card
    have ha : (∑ h, (a h).choose (row g).t) ≤
        (2^(row g).b).choose (row g).t * (row g).d ^ ((row g).t.choose 2) :=
      slice_double_count (fun h i => w.active (w.layout g (h,i)) g = true) (w.subsetBound g)
    have hh := row_density (hr g) a ha
    have he : (∑ x, hit x g) = ∑ h, a h := by
      calc
        _ = ∑ z : Fin (2^(p-(row g).b)) × Fin (2^(row g).b),
            hit (w.layout g z) g := ((w.layout g).sum_comp (fun x => hit x g)).symm
        _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [hit, a, Finset.sum_boole, Nat.cast_id]
    calc
      _ = (∑ h, a h) * scale := by rw [he, Nat.mul_comm]
      _ ≤ (row g).c * 2^p := hh
      _ = _ := Nat.mul_comm _ _
  have hb' : (Finset.univ.filter fun x => w.bad x = true).card ≤ K := w.badBound
  apply weighted_cover_impossible p L K scale (Fintype.card_fin _) (fun x => w.bad x = true)
    hit (fun g => (row g).c) hb' ?_ hcost ?_
  · intro x
    simpa only [hit, Bool.decide_eq_true, Bool.if_true_right] using w.cover x
  · simpa only using hb

end
end GrahamR
