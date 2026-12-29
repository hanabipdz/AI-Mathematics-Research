import Graham.Profiles
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham
abbrev PairIndex (t : ℕ) := {ij : Fin t × Fin t // ij.1 < ij.2}

theorem pairIndex_card (t : ℕ) : Fintype.card (PairIndex t) = t.choose 2 := by
  classical
  rw [Fintype.card_subtype]
  calc
    _ = ((Finset.univ : Finset (Fin t)).powersetCard 2).card := by
      apply Finset.card_bij (fun ij _ => {ij.1, ij.2})
      · intro ij hij
        have h := (Finset.mem_filter.mp hij).2
        simp [Finset.mem_powersetCard, ne_of_lt h]
      · intro a ha b hb he
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have h1 : a.1 = b.1 ∨ a.1 = b.2 := by
          have : a.1 ∈ ({b.1,b.2} : Finset (Fin t)) := by rw [← he]; simp
          simpa using this
        have h2 : a.2 = b.1 ∨ a.2 = b.2 := by
          have : a.2 ∈ ({b.1,b.2} : Finset (Fin t)) := by rw [← he]; simp
          simpa using this
        rcases h1 with h1|h1 <;> rcases h2 with h2|h2
        · exact Prod.ext h1 (by omega)
        · exact Prod.ext h1 h2
        · exfalso; omega
        · exact Prod.ext (by omega) h2
      · intro s hs
        obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        rcases lt_or_gt_of_ne hxy with h|h
        · exact ⟨(x,y), by simp [h], rfl⟩
        · exact ⟨(y,x), by simp [h], Finset.pair_comm _ _⟩
    _ = _ := by simp

theorem two_colour_capacity {t m0 m1 : ℕ} (x : Fin t → Bool)
    (h0 : (Finset.univ.filter fun i => x i = false).card ≤ m0)
    (h1 : (Finset.univ.filter fun i => x i = true).card ≤ m1) :
    t ≤ m0 + m1 := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin t))) (fun i => x i = false)
  have he : (Finset.univ.filter fun i => ¬ x i = false) =
      (Finset.univ.filter fun i => x i = true) := by
    ext i
    cases x i <;> simp
  rw [he, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem complementary_capacity {t m n : ℕ} (a b : Fin t → Bool)
    (hab : ∀ i, a i = !(b i))
    (ha : (Finset.univ.filter fun i => a i = true).card ≤ m)
    (hb : (Finset.univ.filter fun i => b i = true).card ≤ n) :
    t ≤ m+n := by
  have he : (Finset.univ.filter fun i => a i = false) =
      (Finset.univ.filter fun i => b i = true) := by
    ext i
    have hi := hab i
    cases h : b i <;> simp_all
  simpa [Nat.add_comm] using
    (two_colour_capacity a (he ▸ hb) ha)
end Graham
