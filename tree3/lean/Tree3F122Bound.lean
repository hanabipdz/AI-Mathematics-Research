import Tree3F122Controlled

/-! Numeric suffix bound for the S3,F(2,1,1),F(1,2,2) opening. -/
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3

theorem starForkThirdBound_f122 : StarForkThirdBound .f122 := by
  intro len seq hb hl h0 h1 h2
  have hlen3 : 3 ≤ len := hl
  let f : Fin (len - 3) → Fin len := fun i =>
    ⟨i.val + 3, by have := i.isLt; omega⟩
  let tail : Fin (len - 3) → RootedTree := fun i => seq (f i)
  have htb : BudgetBad 7 tail := by
    constructor
    · intro i
      have hh := hb.1 (f i)
      have hfv : (f i).val = i.val + 3 := rfl
      change (seq (f i)).n ≤ 7 + i.val
      omega
    · intro i j hij
      refine hb.2 (f i) (f j) ?_
      apply Fin.lt_def.mpr
      dsimp [f]
      have := Fin.lt_def.mp hij
      omega
  have hs : ∀ i, ¬ Embeds Shape.star3.tree (tail i) := by
    intro i hi
    exact hb.2 ⟨0, by omega⟩ (f i) (by
      apply Fin.lt_def.mpr
      dsimp [f]
      omega) (by
        simpa only [tail, f, Function.comp_apply, h0] using hi)
  have hf211 : ∀ i, ¬ Embeds (Shape.fork 2 1 1).tree (tail i) := by
    intro i hi
    exact hb.2 ⟨1, by omega⟩ (f i) (by
      apply Fin.lt_def.mpr
      dsimp [f]
      omega) (by
        simpa only [tail, f, Function.comp_apply, h1] using hi)
  have hf122 : ∀ i, ¬ Embeds (Shape.fork 1 2 2).tree (tail i) := by
    intro i hi
    exact hb.2 ⟨2, by omega⟩ (f i) (by
      apply Fin.lt_def.mpr
      dsimp [f]
      omega) (by
        simpa only [tail, f, Function.comp_apply, h2, Openings.ThirdPattern.tree] using hi)
  have hex : ∀ i : Fin (len - 3), ∃ p : Thin122.Code, Thin122.Represents (tail i) p :=
    fun i => Thin122.classify (tail i) (hs i) (hf211 i) (hf122 i)
  choose code hcode using hex
  have hexn : ∀ i : Fin (len - 3), ∃ q : Thin122.Code,
      Thin122.Represents (tail i) q ∧ Thin122.Normalized q :=
    fun i => Thin122.exists_normalized_rep (hs i) (code i) (hcode i)
  choose q hq using hexn
  let pterm : Fin (len - 3) → Terminal.Code := fun i => Thin122.toTerm (q i)
  have hpv : ∀ i, (pterm i).valid := fun i =>
    Thin122.toTerm_valid_norm (hq i).1 (hq i).2
  have hpn : ∀ i, (pterm i).normal := fun i =>
    Thin122.toTerm_normal (hq i).1 (hq i).2
  have hpc : ∀ i, (pterm i).cost ≤ 7 + i.val := by
    intro i
    change (Thin122.toTerm (q i)).cost ≤ 7 + i.val
    rw [Thin122.toTerm_cost_eq (hq i).1 (hq i).2]
    exact htb.1 i
  have hpb : ∀ i j, i < j → ¬ (pterm i).le (pterm j) := by
    intro i j hij hle
    exact htb.2 i j hij
      (Thin122.toTerm_le_embeds (hq i).1 (hq j).1 (hq i).2 (hq j).2 hle)
  have ht := Thin122.terminal_controlled7_normal_bound pterm hpv hpn hpc hpb
  omega

end WeakTree3
