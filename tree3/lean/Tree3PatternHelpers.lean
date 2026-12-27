import Tree3WordBound

set_option maxHeartbeats 4000000
namespace WeakTree3
namespace RootedTree

theorem wordLe_10_of_one_at_before_end {w : List Nat} {q : Nat}
    (hq : q < w.length) (hbefore : q + 1 < w.length)
    (hget : w.get ⟨q, hq⟩ = 1) : WordLe [1,0] w := by
  induction w generalizing q with
  | nil => simp at hq
  | cons x w ih =>
      cases q with
      | zero =>
          have hx : x = 1 := by simpa using hget
          subst x
          have hwlen : 0 < w.length := by simpa using hbefore
          cases w with
          | nil => simp at hwlen
          | cons y ys =>
              exact WordLe.cons le_rfl (WordLe.cons (Nat.zero_le y) (WordLe.nil _))
      | succ q' =>
          have hq' : q' < w.length := by simpa using hq
          have hbefore' : q' + 1 < w.length := by simpa using hbefore
          have hget' : w.get ⟨q', hq'⟩ = 1 := by simpa using hget
          exact WordLe.skip (ih hq' hbefore' hget')

theorem wordLe_110_of_two_ones_not_last : ∀ {v : List Nat} {p q : Fin v.length},
    p.val < q.val → q.val + 1 < v.length → v.get p = 1 → v.get q = 1 →
    WordLe [1,1,0] v := by
  intro v
  induction v with
  | nil => intro p q _ _ _ _; exact Fin.elim0 p
  | cons x w ih =>
      intro p q hpq hbefore hp hq
      by_cases hp0 : p.val = 0
      · have hpx : x = 1 := by
          have h := hp
          have hpfin : p = ⟨0, by simpa using p.isLt⟩ := Fin.ext hp0
          rw [hpfin] at h
          simpa using h
        subst x
        have hqpos : 1 ≤ q.val := by omega
        let q' : Fin w.length := ⟨q.val - 1, by
          have := q.isLt
          have hlen : (1 :: w).length = w.length + 1 := rfl
          omega⟩
        have hqeq : q = q'.succ := by apply Fin.ext; dsimp [q']; omega
        have hqget : w.get q' = 1 := by
          have h := hq; rw [hqeq] at h; simpa using h
        have hq'lt : q'.val < w.length := q'.isLt
        have hq'before : q'.val + 1 < w.length := by
          have hb := hbefore
          rw [hqeq] at hb
          simpa using hb
        have h10 := wordLe_10_of_one_at_before_end hq'lt hq'before hqget
        exact WordLe.cons le_rfl h10
      · have hppos : 0 < p.val := by omega
        have hplt : p.val < w.length + 1 := by simpa using p.isLt
        have hqlt : q.val < w.length + 1 := by simpa using q.isLt
        let p' : Fin w.length := ⟨p.val - 1, by omega⟩
        let q' : Fin w.length := ⟨q.val - 1, by omega⟩
        have hpeq : p = p'.succ := by apply Fin.ext; dsimp [p']; omega
        have hqeq : q = q'.succ := by apply Fin.ext; dsimp [q']; omega
        have hpg : w.get p' = 1 := by
          have h := hp; rw [hpeq] at h; simpa using h
        have hqg : w.get q' = 1 := by
          have h := hq; rw [hqeq] at h; simpa using h
        have hpq' : p'.val < q'.val := by
          dsimp [p', q']
          have h := Fin.lt_def.mp hpq
          omega
        have hbef' : q'.val + 1 < w.length := by
          have hb := hbefore
          rw [hqeq] at hb
          simpa using hb
        have hrec := ih (p := p') (q := q') hpq' hbef' hpg hqg
        exact WordLe.skip hrec

theorem wordLe_110_of_count_ge_three {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : 3 ≤ v.count 1) :
    WordLe [1,1,0] v := by
  classical
  induction v with
  | nil => simp at hc
  | cons x w ih =>
      have hx := hb x (by simp)
      have hwb : ∀ y ∈ w, y = 0 ∨ y = 1 := fun y hy => hb y (by simp [hy])
      rcases hx with hx0 | hx1
      · subst x
        have hc' : 3 ≤ w.count 1 := by simpa using hc
        exact WordLe.skip (ih hwb hc')
      · subst x
        have hcwpos : 2 ≤ w.count 1 := by simp at hc; omega
        by_cases hw3 : 3 ≤ w.count 1
        · exact WordLe.skip (ih hwb hw3)
        · have hcw : w.count 1 = 2 := by omega
          let p : Fin (1 :: w).length := ⟨0, by simp⟩
          let q : Fin (1 :: w).length := ⟨twoA w + 1, by
            have hlen := length_of_count_two_form hwb hcw
            simp only [List.length_cons]
            omega⟩
          have hpget : (1 :: w).get p = 1 := by rfl
          have hqget : (1 :: w).get q = 1 := by
            have hf : w.get ⟨twoA w, by
              have hlen := length_of_count_two_form hwb hcw; omega⟩ = 1 :=
              get_first_one_of_count_two hwb hcw
            -- q index is succ of first one index in w
            have hfin : q = (⟨twoA w, by
              have hlen := length_of_count_two_form hwb hcw; omega⟩ : Fin w.length).succ := by
              apply Fin.ext
              dsimp [q]
            rw [hfin]
            simpa using hf
          have hpq : p.val < q.val := by dsimp [p, q]; omega
          have hbef : q.val + 1 < (1 :: w).length := by
            have hlen := length_of_count_two_form hwb hcw
            dsimp [q]
            change twoA w + 1 + 1 < w.length + 1
            omega
          exact wordLe_110_of_two_ones_not_last hpq hbef hpget hqget

theorem twoC_eq_zero_of_avoid110 {v : List Nat}
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) (hc2 : v.count 1 = 2)
    (havoid : ¬ WordLe [1,1,0] v) : twoC v = 0 := by
  classical
  by_contra hne
  have hCpos : 0 < twoC v := by omega
  have hp : twoA v < v.length := by
    have hlen := length_of_count_two_form hbv hc2; omega
  have hq : twoA v + twoB v + 1 < v.length := by
    have hlen := length_of_count_two_form hbv hc2; omega
  have hqbefore : twoA v + twoB v + 1 + 1 < v.length := by
    have hlen := length_of_count_two_form hbv hc2; omega
  have hpq : twoA v < twoA v + twoB v + 1 := by omega
  have hgetp := get_first_one_of_count_two hbv hc2
  have hgetq := get_second_one_of_count_two hbv hc2
  exact havoid (wordLe_110_of_two_ones_not_last hpq hqbefore hgetp hgetq)

theorem cover110_two {v : List Nat} {z0 w0 : Nat}
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) (hc2 : v.count 1 = 2)
    (hC0 : twoC v = 0)
    (havoidFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v) :
    twoA v + 1 ≤ z0 ∨ twoB v + 2 ≤ w0 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨hAge, hBge⟩ := h
  have hlen := length_of_count_two_form hbv hc2
  have hC0' := hC0
  have hwle : w0 ≤ v.length - 1 - twoA v := by omega
  have hzle : z0 ≤ twoA v := by omega
  exact havoidFirst (wordLe_one_literal_to_two_first hbv hc2 hzle hwle)

theorem wordLe_11_of_head_one_later {w : List Nat}
    (hb : ∀ x ∈ w, x = 0 ∨ x = 1)
    (hlen : 0 < w.length) (hhead : w.get ⟨0, hlen⟩ = 1)
    {q : Nat} (hqpos : 1 ≤ q) (hqlt : q < w.length)
    (hqget : w.get ⟨q, hqlt⟩ = 1) : WordLe [1,1] w := by
  classical
  cases w with
  | nil => simp at hlen
  | cons y ys =>
      have hy : y = 1 := by simpa using hhead
      subst y
      have hqlt' : q < ys.length + 1 := by simpa using hqlt
      have hq'lt : q - 1 < ys.length := by omega
      have hq'get : ys.get ⟨q - 1, hq'lt⟩ = 1 := by
        have hfin : (⟨q, hqlt⟩ : Fin (1 :: ys).length) =
            (⟨q - 1, hq'lt⟩ : Fin ys.length).succ := by
          apply Fin.ext
          dsimp
          omega
        have h := hqget
        rw [hfin] at h
        simpa using h
      have hysb : ∀ x ∈ ys, x = 0 ∨ x = 1 := fun x hx => hb x (by simp [hx])
      have hmem : (1 : Nat) ∈ ys := by
        have := List.get_mem ys ⟨q - 1, hq'lt⟩
        rwa [hq'get] at this
      have hcpos : 0 < ys.count 1 := List.count_pos_iff.mpr hmem
      have h1 := wordLe_one_of_count_pos hysb hcpos
      exact WordLe.cons le_rfl h1

theorem wordLe_011_of_two_ones_after_start : ∀ {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) {p q : Fin v.length},
    1 ≤ p.val → p.val < q.val → v.get p = 1 → v.get q = 1 →
    WordLe [0,1,1] v := by
  intro v
  induction v with
  | nil => intro hb p q _ _ _ _; exact Fin.elim0 p
  | cons x w ih =>
      intro hb p q hp1 hpq hp hq
      have hxb : x = 0 ∨ x = 1 := hb x (by simp)
      have hwb : ∀ y ∈ w, y = 0 ∨ y = 1 := fun y hy => hb y (by simp [hy])
      by_cases hp0 : p.val = 0
      · omega
      · have hppos : 0 < p.val := by omega
        have hplt : p.val < w.length + 1 := by simpa using p.isLt
        have hqlt0 : q.val < w.length + 1 := by simpa using q.isLt
        let p' : Fin w.length := ⟨p.val - 1, by omega⟩
        let q' : Fin w.length := ⟨q.val - 1, by omega⟩
        have hpeq : p = p'.succ := by apply Fin.ext; dsimp [p']; omega
        have hqeq : q = q'.succ := by apply Fin.ext; dsimp [q']; omega
        have hpg : w.get p' = 1 := by
          have h := hp; rw [hpeq] at h; simpa using h
        have hqg : w.get q' = 1 := by
          have h := hq; rw [hqeq] at h; simpa using h
        have hpq' : p'.val < q'.val := by
          dsimp [p', q']; have := Fin.lt_def.mp hpq; omega
        by_cases hp'0 : p'.val = 0
        · -- p is the first position after head: source 0 matches head, then [1,1] in w
          have hwlen : 0 < w.length := by have := p'.isLt; omega
          have hhead : w.get ⟨0, hwlen⟩ = 1 := by
            have hfin : p' = ⟨0, hwlen⟩ := Fin.ext hp'0
            rw [hfin] at hpg
            exact hpg
          have hq'pos : 1 ≤ q'.val := by omega
          have h11 := wordLe_11_of_head_one_later hwb hwlen hhead hq'pos q'.isLt hqg
          exact WordLe.cons (Nat.zero_le x) h11
        · have hp'pos : 1 ≤ p'.val := by omega
          have hrec := ih hwb (p := p') (q := q') hp'pos hpq' hpg hqg
          exact WordLe.skip hrec

theorem wordLe_011_of_count_ge_three {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : 3 ≤ v.count 1) :
    WordLe [0,1,1] v := by
  classical
  induction v with
  | nil => simp at hc
  | cons x w ih =>
      have hx := hb x (by simp)
      have hwb : ∀ y ∈ w, y = 0 ∨ y = 1 := fun y hy => hb y (by simp [hy])
      rcases hx with hx0 | hx1
      · subst x
        have hc' : 3 ≤ w.count 1 := by simpa using hc
        exact WordLe.skip (ih hwb hc')
      · subst x
        have hcwpos : 2 ≤ w.count 1 := by simp at hc; omega
        by_cases hw3 : 3 ≤ w.count 1
        · exact WordLe.skip (ih hwb hw3)
        · have hcw : w.count 1 = 2 := by omega
          let p : Fin (1 :: w).length := ⟨twoA w + 1, by
            have hlen := length_of_count_two_form hwb hcw
            change twoA w + 1 < w.length + 1
            omega⟩
          let q : Fin (1 :: w).length := ⟨twoA w + twoB w + 2, by
            have hlen := length_of_count_two_form hwb hcw
            change twoA w + twoB w + 2 < w.length + 1
            omega⟩
          have hpval : 1 ≤ p.val := by dsimp [p]; omega
          have hpq : p.val < q.val := by dsimp [p, q]; omega
          have hpget : (1 :: w).get p = 1 := by
            have hf := get_first_one_of_count_two hwb hcw
            have hfin : p = (⟨twoA w, by
                have hlen := length_of_count_two_form hwb hcw; omega⟩ : Fin w.length).succ := by
              apply Fin.ext; dsimp [p]
            rw [hfin]
            simpa using hf
          have hqget : (1 :: w).get q = 1 := by
            have hf := get_second_one_of_count_two hwb hcw
            have hfin : q = (⟨twoA w + twoB w + 1, by
                have hlen := length_of_count_two_form hwb hcw; omega⟩ : Fin w.length).succ := by
              apply Fin.ext; dsimp [q]
            rw [hfin]
            simpa using hf
          exact wordLe_011_of_two_ones_after_start hb hpval hpq hpget hqget

theorem twoA_eq_zero_of_avoid011 {v : List Nat}
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) (hc2 : v.count 1 = 2)
    (havoid : ¬ WordLe [0,1,1] v) : twoA v = 0 := by
  classical
  by_contra hne
  have hApos : 0 < twoA v := by omega
  have hp : twoA v < v.length := by
    have hlen := length_of_count_two_form hbv hc2; omega
  have hq : twoA v + twoB v + 1 < v.length := by
    have hlen := length_of_count_two_form hbv hc2; omega
  have hpq : twoA v < twoA v + twoB v + 1 := by omega
  have hp1 : 1 ≤ twoA v := by omega
  have hgetp := get_first_one_of_count_two hbv hc2
  have hgetq := get_second_one_of_count_two hbv hc2
  exact havoid (wordLe_011_of_two_ones_after_start hbv hp1 hpq hgetp hgetq)

theorem cover011_two {v : List Nat} {z0 w0 : Nat}
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) (hc2 : v.count 1 = 2)
    (hA0 : twoA v = 0)
    (havoidFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v) :
    twoB v + 2 ≤ z0 ∨ twoC v + 1 ≤ w0 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨hBge, hCge⟩ := h
  have hlen := length_of_count_two_form hbv hc2
  have hA0' := hA0
  have hzle : z0 ≤ twoA v + twoB v + 1 := by omega
  have hwle : w0 ≤ twoC v := by omega
  exact havoidFirst (wordLe_one_literal_to_two_second hbv hc2 hzle hwle)

end RootedTree
end WeakTree3
