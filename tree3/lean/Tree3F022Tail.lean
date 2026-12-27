import Tree3F022Reflect

set_option maxHeartbeats 4000000
namespace WeakTree3
namespace RootedTree

theorem tail_after_A1_101 (m z0 w0 : Nat) (rest : Fin m → RootedTree)
    (hsz : z0 + w0 ≤ 18)
    (hbits : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1)
    (hcost : ∀ k, (rest k).word.length + (rest k).word.count 1 ≤ 21 + k.val)
    (hav101 : ∀ k, ¬ WordLe [1,0,1] (rest k).word)
    (havFirst : ∀ k, ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0)
      (rest k).word)
    (hbad : ∀ i j, i < j → ¬ Embeds (rest i) (rest j))
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (rest i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i)) :
    59 + m ≤ 60 * 2 ^ 37 := by
  classical
  let tag : Fin m → Nat := fun k => tag101 z0 w0 (rest k).word
  let level : Fin m → Nat := fun k => level101 z0 w0 (rest k).word
  have hc2 (k : Fin m) : (rest k).word.count 1 ≤ 2 :=
    count_le_two_of_avoid101 (hbits k) (hav101 k)
  have htag (k : Fin m) : tag k < 37 :=
    tag101_lt hsz (hbits k) (hc2 k) (hav101 k) (havFirst k)
  have hlevlen (k : Fin m) : level k ≤ (rest k).word.length :=
    level101_le_length (hbits k) (hc2 k)
  have hsum (k : Fin m) : tag k + level k ≤ 59 + k.val := by
    have ht := htag k
    have hl := hlevlen k
    have hc := hcost k
    omega
  have hdesc (i j : Fin m) (hij : i < j) (he : tag i = tag j) :
      level j < level i := by
    by_contra hn
    have hle : level i ≤ level j := by omega
    dsimp [tag, level] at he hle
    have hwle : WordLe (rest i).word (rest j).word :=
      tag101_reflect hsz (hbits i) (hbits j) (hc2 i) (hc2 j)
        (hav101 i) (hav101 j) (havFirst i) (havFirst j) he hle
    exact hbad i j hij (embeds_of_wordLe _ _ (hs i) (hf i) (hs j) (hf j) hwle)
  have hbdd := colored_desc_bound (t := 59) (K := 37) tag level htag hsum hdesc
  simpa only [Nat.reduceAdd, Nat.reduceMul] using hbdd

end RootedTree
end WeakTree3
