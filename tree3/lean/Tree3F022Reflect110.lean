import Tree3F022Bound110

set_option maxHeartbeats 4000000
namespace WeakTree3
namespace RootedTree

theorem arith110_A_B (z0 w0 Au Bv : Nat) (hA : Au + 1 ≤ z0) :
    z0 + w0 + Au ≠ z0 + w0 + z0 + Bv := by omega

theorem arith110_cancel_A {z0 w0 Au Av : Nat}
    (h : z0 + w0 + Au = z0 + w0 + Av) : Au = Av := by omega

theorem arith110_cancel_B {z0 w0 Bu Bv : Nat}
    (h : z0 + w0 + z0 + Bu = z0 + w0 + z0 + Bv) : Bu = Bv := by omega

theorem arith110_le_A {z0 w0 a b : Nat} (h : z0 + w0 + a = z0 + w0 + b) : a ≤ b := by omega

theorem tag110_count_one_lt_s {z0 w0 : Nat} {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hv1 : v.count 1 = 1)
    (havFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v) :
    tag110 z0 w0 v < z0 + w0 := by
  rw [tag110_one_eq hv1]
  by_cases hz : firstOneIdx v < z0
  · rw [if_pos hz]; omega
  · rw [if_neg hz]
    have hnotw : ¬ w0 ≤ v.length - firstOneIdx v - 1 := by
      intro hwle; exact havFirst (wordLe_one_literal_to_one hb hv1 (by omega) hwle)
    omega

theorem tag110_count_two_ge_s {z0 w0 : Nat} {v : List Nat}
    (hv2 : v.count 1 = 2) : z0 + w0 ≤ tag110 z0 w0 v := by
  rw [tag110_two_eq hv2]
  split_ifs <;> omega

theorem tag110_reflect_one_one {z0 w0 : Nat} {u v : List Nat}
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hu1 : u.count 1 = 1) (hv1 : v.count 1 = 1)
    (htag : tag110 z0 w0 u = tag110 z0 w0 v)
    (hlev : level110 z0 w0 u ≤ level110 z0 w0 v) :
    WordLe u v := by
  classical
  let zu := firstOneIdx u
  let wu := u.length - zu - 1
  let zv := firstOneIdx v
  let wv := v.length - zv - 1
  have htu : tag110 z0 w0 u = (if zu < z0 then zu else z0 + wu) := tag110_one_eq hu1
  have hlu : level110 z0 w0 u = (if zu < z0 then wu else zu - z0) := level110_one_eq hu1
  have htv : tag110 z0 w0 v = (if zv < z0 then zv else z0 + wv) := tag110_one_eq hv1
  have hlv : level110 z0 w0 v = (if zv < z0 then wv else zv - z0) := level110_one_eq hv1
  rw [htu, htv] at htag
  rw [hlu, hlv] at hlev
  by_cases hzu : zu < z0 <;> by_cases hzv : zv < z0
  · rw [if_pos hzu, if_pos hzv] at htag hlev
    exact wordLe_one_form_of_coords hbu hbv hu1 hv1 (by omega) (by omega)
  · rw [if_pos hzu, if_neg hzv] at htag; omega
  · rw [if_neg hzu, if_pos hzv] at htag; omega
  · rw [if_neg hzu, if_neg hzv] at htag hlev
    exact wordLe_one_form_of_coords hbu hbv hu1 hv1 (by omega) (by omega)

theorem tag110_reflect_two_two {z0 w0 : Nat} {u v : List Nat}
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hu2 : u.count 1 = 2) (hv2 : v.count 1 = 2)
    (havu : ¬ WordLe [1,1,0] u) (havv : ¬ WordLe [1,1,0] v)
    (htag : tag110 z0 w0 u = tag110 z0 w0 v)
    (hlev : level110 z0 w0 u ≤ level110 z0 w0 v) :
    WordLe u v := by
  classical
  let Au := twoA u
  let Bu := twoB u
  let Cu := twoC u
  let Av := twoA v
  let Bv := twoB v
  let Cv := twoC v
  have hCu0 : Cu = 0 := by dsimp [Cu]; exact twoC_eq_zero_of_avoid110 hbu hu2 havu
  have hCv0 : Cv = 0 := by dsimp [Cv]; exact twoC_eq_zero_of_avoid110 hbv hv2 havv
  have htu : tag110 z0 w0 u =
      if Au + 1 ≤ z0 then z0 + w0 + Au else z0 + w0 + z0 + Bu := tag110_two_eq hu2
  have hlu : level110 z0 w0 u = if Au + 1 ≤ z0 then Bu else Au := level110_two_eq hu2
  have htv : tag110 z0 w0 v =
      if Av + 1 ≤ z0 then z0 + w0 + Av else z0 + w0 + z0 + Bv := tag110_two_eq hv2
  have hlv : level110 z0 w0 v = if Av + 1 ≤ z0 then Bv else Av := level110_two_eq hv2
  rw [htu, htv] at htag
  rw [hlu, hlv] at hlev
  by_cases huA : Au + 1 ≤ z0 <;> by_cases hvA : Av + 1 ≤ z0
  · rw [if_pos huA, if_pos hvA] at htag hlev
    have hAeq : Au = Av := arith110_cancel_A htag
    have hCle : Cu ≤ Cv := by rw [hCu0, hCv0]
    exact wordLe_of_two_coord hbu hbv hu2 hv2 (le_of_eq hAeq) hlev hCle
  · rw [if_pos huA, if_neg hvA] at htag
    exact False.elim ((arith110_A_B z0 w0 Au Bv huA) htag)
  · rw [if_neg huA, if_pos hvA] at htag
    exact False.elim ((Ne.symm (arith110_A_B z0 w0 Av Bu hvA)) htag)
  · rw [if_neg huA, if_neg hvA] at htag hlev
    have hBeq : Bu = Bv := arith110_cancel_B htag
    have hCle : Cu ≤ Cv := by rw [hCu0, hCv0]
    exact wordLe_of_two_coord hbu hbv hu2 hv2 hlev (le_of_eq hBeq) hCle

theorem tag110_reflect {z0 w0 : Nat} {u v : List Nat}
    (hsz : z0 + w0 ≤ 18)
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hcu : u.count 1 ≤ 2) (hcv : v.count 1 ≤ 2)
    (havu : ¬ WordLe [1,1,0] u) (havv : ¬ WordLe [1,1,0] v)
    (havuFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) u)
    (havvFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v)
    (htag : tag110 z0 w0 u = tag110 z0 w0 v)
    (hlev : level110 z0 w0 u ≤ level110 z0 w0 v) :
    WordLe u v := by
  classical
  by_cases hu0 : u.count 1 = 0
  · by_cases hv0 : v.count 1 = 0
    · have hu := all_zero_of_count_zero hbu hu0
      have hv := all_zero_of_count_zero hbv hv0
      rw [level110_zero_eq hu0, level110_zero_eq hv0] at hlev
      rw [hu, hv]
      exact wordLe_replicate_zero_of_le hlev
    · have hvpos : 0 < v.count 1 := by omega
      have htu : tag110 z0 w0 u = 36 := tag110_zero_eq hu0
      have htv := tag110_pos_lt36 hsz hbv hcv havv havvFirst hvpos
      omega
  · have hupos : 0 < u.count 1 := by omega
    by_cases hv0 : v.count 1 = 0
    · have htv : tag110 z0 w0 v = 36 := tag110_zero_eq hv0
      have htu := tag110_pos_lt36 hsz hbu hcu havu havuFirst hupos
      omega
    · by_cases hu1 : u.count 1 = 1
      · by_cases hv1 : v.count 1 = 1
        · exact tag110_reflect_one_one hbu hbv hu1 hv1 htag hlev
        · have hv2 : v.count 1 = 2 := by omega
          have htu := tag110_count_one_lt_s hbu hu1 havuFirst
          have htv := tag110_count_two_ge_s (z0 := z0) (w0 := w0) hv2
          omega
      · have hu2 : u.count 1 = 2 := by omega
        by_cases hv1 : v.count 1 = 1
        · have htv := tag110_count_one_lt_s hbv hv1 havvFirst
          have htu := tag110_count_two_ge_s (z0 := z0) (w0 := w0) hu2
          omega
        · have hv2 : v.count 1 = 2 := by omega
          exact tag110_reflect_two_two hbu hbv hu2 hv2 havu havv htag hlev

theorem tail_after_A1_110 (m z0 w0 : Nat) (rest : Fin m → RootedTree)
    (hsz : z0 + w0 ≤ 18)
    (hbits : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1)
    (hcost : ∀ k, (rest k).word.length + (rest k).word.count 1 ≤ 21 + k.val)
    (hav110 : ∀ k, ¬ WordLe [1,1,0] (rest k).word)
    (havFirst : ∀ k, ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0)
      (rest k).word)
    (hbad : ∀ i j, i < j → ¬ Embeds (rest i) (rest j))
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (rest i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i)) :
    59 + m ≤ 60 * 2 ^ 37 := by
  classical
  let tag : Fin m → Nat := fun k => tag110 z0 w0 (rest k).word
  let level : Fin m → Nat := fun k => level110 z0 w0 (rest k).word
  have hc2 (k : Fin m) : (rest k).word.count 1 ≤ 2 := by
    by_contra hn
    exact hav110 k (wordLe_110_of_count_ge_three (hbits k) (by omega))
  have htag (k : Fin m) : tag k < 37 :=
    tag110_lt37 hsz (hbits k) (hc2 k) (hav110 k) (havFirst k)
  have hlevlen (k : Fin m) : level k ≤ (rest k).word.length :=
    level110_le_length (hbits k) (hc2 k)
  have hsum (k : Fin m) : tag k + level k ≤ 59 + k.val := by
    have ht := htag k; have hl := hlevlen k; have hc := hcost k; omega
  have hdesc (i j : Fin m) (hij : i < j) (he : tag i = tag j) :
      level j < level i := by
    by_contra hn
    have hle : level i ≤ level j := by omega
    dsimp [tag, level] at he hle
    have hwle := tag110_reflect hsz (hbits i) (hbits j) (hc2 i) (hc2 j)
      (hav110 i) (hav110 j) (havFirst i) (havFirst j) he hle
    exact hbad i j hij (embeds_of_wordLe _ _ (hs i) (hf i) (hs j) (hf j) hwle)
  have hbdd := colored_desc_bound (t := 59) (K := 37) tag level htag hsum hdesc
  simpa only [Nat.reduceAdd, Nat.reduceMul] using hbdd

end RootedTree
end WeakTree3
