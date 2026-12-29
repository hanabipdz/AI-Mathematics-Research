import Graham.CountingBase

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

private theorem product_filter_card {α : Type*} [DecidableEq α]
    (n : ℕ) (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (((Finset.univ : Finset (Fin n)).product s).filter fun z => p z.2).card =
      n * (s.filter p).card := by
  have he : (((Finset.univ : Finset (Fin n)).product s).filter fun z => p z.2) =
      (Finset.univ : Finset (Fin n)).product (s.filter p) := by
    ext z
    rcases z with ⟨i,a⟩
    simp [and_comm]
  calc
    _ = ((Finset.univ : Finset (Fin n)).product (s.filter p)).card := congrArg _ he
    _ = _ := by
      simpa using (Finset.card_product (Finset.univ : Finset (Fin n)) (s.filter p))

theorem tagged_filter_card (p : GroupKey → Prop) [DecidablePred p] :
    (selectedGroups.filter fun k => p k.2).card =
      72 * (untaggedGroups.filter p).card :=
  product_filter_card 72 untaggedGroups p

theorem selectedGroups_card_eq :
    selectedGroups.card = 72 * untaggedGroups.card := by
  exact (Finset.card_product (Finset.univ : Finset (Fin 72)) untaggedGroups).trans
    (by rw [Finset.card_univ, Fintype.card_fin])

end Graham
