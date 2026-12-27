import Tree3F022Tail
import Tree3F022Reflect011

set_option maxHeartbeats 8000000
namespace WeakTree3
namespace RootedTree

theorem tail_o2_generic
    (m : Nat) (rest : Fin m → RootedTree) (wpat : List Nat)
    (coord1 coord2 : List Nat → Nat)
    (hcoord_sum : ∀ v, (∀ x ∈ v, x = 0 ∨ x = 1) → v.count 1 = 2 →
      ¬ WordLe wpat v → coord1 v + coord2 v + 4 = v.length + 2)
    (hcoord_le : ∀ u v, (∀ x ∈ u, x = 0 ∨ x = 1) → (∀ x ∈ v, x = 0 ∨ x = 1) →
      u.count 1 = 2 → v.count 1 = 2 → ¬ WordLe wpat u → ¬ WordLe wpat v →
      coord1 u ≤ coord1 v → coord2 u ≤ coord2 v → WordLe u v)
    (hcount3 : ∀ v, (∀ x ∈ v, x = 0 ∨ x = 1) → 3 ≤ v.count 1 → WordLe wpat v)
    (hAfter : ∀ (m' z0 w0 : Nat) (suffix : Fin m' → RootedTree),
      z0 + w0 ≤ 18 →
      (∀ k, ∀ x ∈ (suffix k).word, x = 0 ∨ x = 1) →
      (∀ k, (suffix k).word.length + (suffix k).word.count 1 ≤ 21 + k.val) →
      (∀ k, ¬ WordLe wpat (suffix k).word) →
      (∀ k, ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0)
        (suffix k).word) →
      (∀ i j, i < j → ¬ Embeds (suffix i) (suffix j)) →
      (∀ i, ¬ Embeds Shape.star3.tree (suffix i)) →
      (∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (suffix i)) →
      59 + m' ≤ 60 * 2 ^ 37)
    (hbits : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1)
    (hcost : ∀ k, (rest k).word.length + (rest k).word.count 1 ≤ 6 + k.val)
    (havoid : ∀ k, ¬ WordLe wpat (rest k).word)
    (hbad : ∀ i j, i < j → ¬ Embeds (rest i) (rest j))
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (rest i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i)) :
    m ≤ 15 + 60 * 2 ^ 37 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · omega
  by_cases hall2 : ∀ k : Fin m, (rest k).word.count 1 = 2
  · let A : Fin m → Nat := fun k => coord1 (rest k).word
    let B : Fin m → Nat := fun k => coord2 (rest k).word
    have hsum2 : ∀ k, A k + B k ≤ 2 + k.val := by
      intro k
      have hcs := hcoord_sum (rest k).word (hbits k) (hall2 k) (havoid k)
      have hc := hcost k
      rw [hall2 k] at hc
      dsimp [A, B]
      omega
    have hbad2 : ∀ i j, i < j → ¬ (A i ≤ A j ∧ B i ≤ B j) := by
      intro i j hij hle
      apply hbad i j hij
      exact embeds_of_wordLe _ _ (hs i) (hf i) (hs j) (hf j)
        (hcoord_le (rest i).word (rest j).word (hbits i) (hbits j) (hall2 i) (hall2 j)
          (havoid i) (havoid j) hle.1 hle.2)
    have hprod := product2_T2_bound A B hsum2 hbad2
    omega
  · push_neg at hall2
    let S : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => (rest k).word.count 1 ≠ 2)
    have hSne : S.Nonempty := by
      obtain ⟨k, hk⟩ := hall2
      exact ⟨k, by simp [S, hk]⟩
    let t : Fin m := S.min' hSne
    have htS : t ∈ S := Finset.min'_mem S hSne
    have htmin : ∀ k ∈ S, t ≤ k := fun k hk => Finset.min'_le S k hk
    have htnot2 : (rest t).word.count 1 ≠ 2 := by simpa [S] using htS
    let preIdx : Fin t.val → Fin m := fun k =>
      ⟨k.val, by have hk := k.isLt; have ht := t.isLt; omega⟩
    let pre : Fin t.val → RootedTree := fun k => rest (preIdx k)
    have hpre2 : ∀ k : Fin t.val, (pre k).word.count 1 = 2 := by
      intro k
      by_contra hk
      have hkS : preIdx k ∈ S := by simp [S, pre, preIdx, hk]
      have hle : t ≤ preIdx k := htmin (preIdx k) hkS
      have hltfin : preIdx k < t := by
        change (preIdx k).val < t.val
        exact k.isLt
      exact (not_lt_of_ge hle) hltfin
    have ht_bound : t.val ≤ 14 := by
      let A : Fin t.val → Nat := fun k => coord1 (pre k).word
      let B : Fin t.val → Nat := fun k => coord2 (pre k).word
      have hsum2 : ∀ k, A k + B k ≤ 2 + k.val := by
        intro k
        have hk2 := hpre2 k
        have hcs := hcoord_sum (pre k).word (hbits (preIdx k)) hk2 (havoid (preIdx k))
        have hc : (pre k).word.length + (pre k).word.count 1 ≤ 6 + k.val := hcost (preIdx k)
        rw [hk2] at hc
        have hcs2 : A k + B k + 4 = (pre k).word.length + 2 := by simpa [A, B] using hcs
        omega
      have hbad2 : ∀ i j, i < j → ¬ (A i ≤ A j ∧ B i ≤ B j) := by
        intro i j hij hle
        have hi2 := hpre2 i
        have hj2 := hpre2 j
        have hij' : preIdx i < preIdx j := by
          change i.val < j.val
          exact Fin.lt_def.mp hij
        exact hbad (preIdx i) (preIdx j) hij'
          (embeds_of_wordLe _ _ (hs (preIdx i)) (hf (preIdx i))
            (hs (preIdx j)) (hf (preIdx j))
            (hcoord_le (pre i).word (pre j).word (hbits (preIdx i)) (hbits (preIdx j))
              hi2 hj2 (havoid (preIdx i)) (havoid (preIdx j)) hle.1 hle.2))
      exact product2_T2_bound A B hsum2 hbad2
    have htle2 : (rest t).word.count 1 ≤ 2 := by
      by_contra hn
      exact havoid t (hcount3 (rest t).word (hbits t) (by omega))
    have ht_le1 : (rest t).word.count 1 ≤ 1 := by omega
    let m' : Nat := m - t.val - 1
    have hm'def : m' = m - t.val - 1 := rfl
    let sufIdx : Fin m' → Fin m := fun j =>
      ⟨t.val + 1 + j.val, by
        have hj := j.isLt
        have ht := t.isLt
        omega⟩
    let suf : Fin m' → RootedTree := fun j => rest (sufIdx j)
    have hsuf_bits : ∀ k, ∀ x ∈ (suf k).word, x = 0 ∨ x = 1 := by
      intro k x hx
      exact hbits _ x hx
    have hsuf_bad : ∀ i j, i < j → ¬ Embeds (suf i) (suf j) := by
      intro i j hij
      apply hbad
      change t.val + 1 + i.val < t.val + 1 + j.val
      have := Fin.lt_def.mp hij
      omega
    have hsuf_s : ∀ i, ¬ Embeds Shape.star3.tree (suf i) := fun i => hs _
    have hsuf_f : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (suf i) := fun i => hf _
    have hm_decomp : m = t.val + 1 + m' := by
      dsimp [m']
      have := t.isLt
      omega
    by_cases ht1 : (rest t).word.count 1 = 1
    · let r0 := (rest t).word
      let z0 := firstOneIdx r0
      let w0 := r0.length - z0 - 1
      have hform : r0 = List.replicate z0 0 ++ [1] ++ List.replicate w0 0 := by
        dsimp [r0, z0, w0]
        exact form_of_firstOneIdx (hbits t) ht1
      have hsz : z0 + w0 ≤ 18 := by
        have hlen := congrArg List.length hform
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
        have hc := hcost t
        rw [ht1] at hc
        dsimp [r0, z0, w0] at hlen ⊢
        have htb := ht_bound
        omega
      have hsuf_cost : ∀ k, (suf k).word.length + (suf k).word.count 1 ≤ 21 + k.val := by
        intro k
        have hc := hcost (sufIdx k)
        have htb := ht_bound
        have hk := k.isLt
        change (suf k).word.length + (suf k).word.count 1 ≤ 21 + k.val
        dsimp [suf, sufIdx] at hc ⊢
        omega
      have hsuf_avoidFirst : ∀ k, ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0)
          (suf k).word := by
        intro k hle
        have hle' : WordLe r0 (suf k).word := by simpa [hform] using hle
        have hemb : Embeds (rest t) (suf k) :=
          embeds_of_wordLe _ _ (hs t) (hf t) (hs _) (hf _) hle'
        have hltidx : t < sufIdx k := by
          apply Fin.lt_def.mpr
          dsimp [sufIdx]
          have hk := k.isLt
          have ht := t.isLt
          omega
        exact hbad t _ hltidx hemb
      have hAfter_bound := hAfter m' z0 w0 suf hsz hsuf_bits hsuf_cost
        (fun k => havoid _) hsuf_avoidFirst hsuf_bad hsuf_s hsuf_f
      omega
    · have ht0 : (rest t).word.count 1 = 0 := by omega
      let L := (rest t).word.length
      have hzero : (rest t).word = List.replicate L 0 := by
        dsimp [L]
        exact all_zero_of_count_zero (hbits t) ht0
      have hLle : L ≤ 20 := by
        have hc := hcost t
        rw [ht0] at hc
        have htb := ht_bound
        dsimp [L]
        omega
      have hsuf_avoid : ∀ k, ¬ WordLe (List.replicate L 0) (suf k).word := by
        intro k hle
        have hle' : WordLe (rest t).word (suf k).word := by simpa [hzero] using hle
        have hemb : Embeds (rest t) (suf k) :=
          embeds_of_wordLe _ _ (hs t) (hf t) (hs _) (hf _) hle'
        have hltidx : t < sufIdx k := by
          apply Fin.lt_def.mpr
          dsimp [sufIdx]
          have hk := k.isLt
          have ht := t.isLt
          omega
        exact hbad t _ hltidx hemb
      have hsuf_bound := tail_o0_bound m' L suf hsuf_bits hsuf_avoid hsuf_bad hsuf_s hsuf_f
      have hpow : 2 ^ L ≤ 2 ^ 20 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hLle
      have hnum : 2 ^ 20 ≤ 15 + 60 * 2 ^ 37 := by norm_num
      omega

end RootedTree
end WeakTree3
