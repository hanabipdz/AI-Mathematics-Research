import Tree3F022Generic

set_option maxHeartbeats 8000000
namespace WeakTree3
namespace RootedTree

theorem tail_101_bound (m : Nat) (rest : Fin m → RootedTree)
    (hbits : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1)
    (hcost : ∀ k, (rest k).word.length + (rest k).word.count 1 ≤ 6 + k.val)
    (havoid : ∀ k, ¬ WordLe [1,0,1] (rest k).word)
    (hbad : ∀ i j, i < j → ¬ Embeds (rest i) (rest j))
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (rest i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i)) :
    m ≤ 15 + 60 * 2 ^ 37 :=
  tail_o2_generic m rest [1,0,1] twoA twoC
    (fun v hb hc2 hav => by
      have hB0 := twoB_eq_zero_of_avoid101 hb hc2 hav
      have hlen := length_of_count_two_form hb hc2
      omega)
    (fun u v hbu hbv hcu hcv havu havv hA hC => by
      have hBu := twoB_eq_zero_of_avoid101 hbu hcu havu
      have hBv := twoB_eq_zero_of_avoid101 hbv hcv havv
      have hBle : twoB u ≤ twoB v := by rw [hBu, hBv]
      exact wordLe_of_two_coord hbu hbv hcu hcv hA hBle hC)
    (fun v hb hc => wordLe_101_of_count_ge_three hb hc)
    (fun m' z0 w0 suffix hsz hb hc ha hv hbad hs hf =>
      tail_after_A1_101 m' z0 w0 suffix hsz hb hc ha hv hbad hs hf)
    hbits hcost havoid hbad hs hf

theorem tail_110_bound (m : Nat) (rest : Fin m → RootedTree)
    (hbits : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1)
    (hcost : ∀ k, (rest k).word.length + (rest k).word.count 1 ≤ 6 + k.val)
    (havoid : ∀ k, ¬ WordLe [1,1,0] (rest k).word)
    (hbad : ∀ i j, i < j → ¬ Embeds (rest i) (rest j))
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (rest i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i)) :
    m ≤ 15 + 60 * 2 ^ 37 :=
  tail_o2_generic m rest [1,1,0] twoA twoB
    (fun v hb hc2 hav => by
      have hC0 := twoC_eq_zero_of_avoid110 hb hc2 hav
      have hlen := length_of_count_two_form hb hc2
      omega)
    (fun u v hbu hbv hcu hcv havu havv hA hB => by
      have hCu := twoC_eq_zero_of_avoid110 hbu hcu havu
      have hCv := twoC_eq_zero_of_avoid110 hbv hcv havv
      have hCle : twoC u ≤ twoC v := by rw [hCu, hCv]
      exact wordLe_of_two_coord hbu hbv hcu hcv hA hB hCle)
    (fun v hb hc => wordLe_110_of_count_ge_three hb hc)
    (fun m' z0 w0 suffix hsz hb hc ha hv hbad hs hf =>
      tail_after_A1_110 m' z0 w0 suffix hsz hb hc ha hv hbad hs hf)
    hbits hcost havoid hbad hs hf

theorem tail_011_bound (m : Nat) (rest : Fin m → RootedTree)
    (hbits : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1)
    (hcost : ∀ k, (rest k).word.length + (rest k).word.count 1 ≤ 6 + k.val)
    (havoid : ∀ k, ¬ WordLe [0,1,1] (rest k).word)
    (hbad : ∀ i j, i < j → ¬ Embeds (rest i) (rest j))
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (rest i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i)) :
    m ≤ 15 + 60 * 2 ^ 37 :=
  tail_o2_generic m rest [0,1,1] twoB twoC
    (fun v hb hc2 hav => by
      have hA0 := twoA_eq_zero_of_avoid011 hb hc2 hav
      have hlen := length_of_count_two_form hb hc2
      omega)
    (fun u v hbu hbv hcu hcv havu havv hB hC => by
      have hAu := twoA_eq_zero_of_avoid011 hbu hcu havu
      have hAv := twoA_eq_zero_of_avoid011 hbv hcv havv
      have hAle : twoA u ≤ twoA v := by rw [hAu, hAv]
      exact wordLe_of_two_coord hbu hbv hcu hcv hAle hB hC)
    (fun v hb hc => wordLe_011_of_count_ge_three hb hc)
    (fun m' z0 w0 suffix hsz hb hc ha hv hbad hs hf =>
      tail_after_A1_011 m' z0 w0 suffix hsz hb hc ha hv hbad hs hf)
    hbits hcost havoid hbad hs hf

end RootedTree
end WeakTree3
