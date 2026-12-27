import Tree3ShortClassification

/-! F(1,3,1) after S3,F(2,1,1). Remove at most six
exceptional two-fork trees, then use the existing III-3 certificate. -/
set_option maxHeartbeats 6000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3
namespace Short131

theorem suffix_bound {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 2 1 1).tree (seq i))
    (hg : ∀ i, ¬ Embeds (Shape.fork 1 3 1).tree (seq i)) :
    3+n ≤ TargetBound := by
  classical
  have hex : ∀ i, ∃ c : Mixed.Item ⊕ Fin 6,
      match c with
      | .inl x => Regular (seq i) x
      | .inr k => Exceptional (seq i) k := by
    intro i
    rcases classify (seq i) (hs i) (hf i) (hg i) with ⟨x,hx⟩|⟨k,hk⟩
    · exact ⟨.inl x,hx⟩
    · exact ⟨.inr k,hk⟩
  choose code hcode using hex
  let A : Finset (Fin n) := Finset.univ.filter (fun i => ∃ x, code i = .inl x)
  let E : Finset (Fin n) := Finset.univ.filter (fun i => ¬ ∃ x, code i = .inl x)
  have ha (i : Fin n) : i ∈ A ↔ ∃ x, code i = .inl x := by simp [A]
  have he (i : Fin n) : i ∈ E ↔ ¬ ∃ x, code i = .inl x := by simp [E]
  have hsum : A.card+E.card=n := by
    have hd : Disjoint A E := Finset.disjoint_left.mpr (by
      intro i hi hj; exact (he i).mp hj ((ha i).mp hi))
    have hu : A ∪ E = Finset.univ := by
      ext i
      simp only [Finset.mem_union,Finset.mem_univ,iff_true,ha,he]
      exact em _
    rw [← Finset.card_union_of_disjoint hd,hu,Finset.card_univ,Fintype.card_fin]
  let rc (i : ↥A) : Mixed.Item := Classical.choose ((ha i.val).mp i.property)
  have hrc (i : ↥A) : code i.val = .inl (rc i) :=
    Classical.choose_spec ((ha i.val).mp i.property)
  have hr (i : ↥A) : Regular (seq i.val) (rc i) := by
    simpa only [hrc i] using hcode i.val
  have ex (i : ↥E) : ∃ k, code i.val = .inr k := by
    cases hh : code i.val with
    | inl x => exact False.elim ((he i.val).mp i.property ⟨x,hh⟩)
    | inr k => exact ⟨k,by simp [hh]⟩
  let ec (i : ↥E) : Fin 6 := Classical.choose (ex i)
  have hec (i : ↥E) : code i.val = .inr (ec i) := Classical.choose_spec (ex i)
  have her (i : ↥E) : Exceptional (seq i.val) (ec i) := by
    simpa only [hec i] using hcode i.val
  have heinj : Function.Injective ec := by
    intro i j hij
    apply Subtype.ext
    by_contra hn
    have hj : Exceptional (seq j.val) (ec i) := by rw [hij]; exact her j
    have hi : Exceptional (seq i.val) (ec j) := by rw [← hij]; exact her i
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · exact hb.2 _ _ hlt (exceptional_embeds (her i) hj)
    · exact hb.2 _ _ hgt (exceptional_embeds (her j) hi)
  have hE : E.card ≤ 6 := by
    have hh := Fintype.card_le_of_injective ec heinj
    simpa only [Fintype.card_coe,Fintype.card_fin] using hh
  let a : Fin A.card → ↥A := A.orderIsoOfFin rfl
  let g : Fin A.card → Fin n := fun i => (a i).val
  have hgm : StrictMono g := by
    intro i j hij
    exact (A.orderIsoOfFin rfl).strictMono hij
  have hgs (i : Fin A.card) : (g i).val ≤ i.val+6 := by
    have hh := strictMono_val_bound g hgm i
    omega
  let p : Fin A.card → Mixed.Item := fun i => rc (a i)
  have hp (i : Fin A.card) : Regular (seq (g i)) (p i) := hr (a i)
  let ps := List.ofFn p
  have hfit : Mixed.Fits 13 ps := by
    apply Mixed.fits_ofFn
    intro i
    have hc := regular_cost (hp i)
    have hh := hb.1 (g i)
    have hh' := hgs i
    omega
  have hbad : Mixed.Bad ps := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    exact hb.2 _ _ (hgm hij) (regular_embeds (hp i) (hp j) hle)
  have hall : ∀ x ∈ ps, x.Allowed [0] (initial [0] [4,5,6]) := by
    change ∀ x ∈ List.ofFn p, x.Allowed [0] (initial [0] [4,5,6])
    rw [List.forall_mem_ofFn_iff]
    intro i
    exact regular_allowed (hp i)
  have hh := Mixed.certificate_bound [0] [4,5,6] 13 3298534883324 row_III_3
    row_III_3_closed row_III_3_initial ps hfit hbad hall
  have hlen : ps.length = A.card := by simp [ps]
  unfold TargetBound
  omega

end Short131

theorem starForkThirdBound_f131 : StarForkThirdBound .f131 := by
  intro len seq hb hl h0 h1 h2
  let f : Fin (len-3) → Fin len := fun i => ⟨i.val+3,by have := i.isLt; omega⟩
  let tail : Fin (len-3) → RootedTree := seq ∘ f
  have ht : BudgetBad 7 tail := by
    constructor
    · intro i
      have hh := hb.1 (f i)
      change (seq (f i)).n ≤ i.val+3+4 at hh
      change (seq (f i)).n ≤ 7+i.val
      omega
    · intro i j hij
      exact hb.2 (f i) (f j) (by
        change i.val+3 < j.val+3
        have hh : i.val < j.val := hij
        omega)
  have hs (i : Fin (len-3)) : ¬ Embeds Shape.star3.tree (tail i) := by
    intro hi
    apply hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h0] using hi
  have hf (i : Fin (len-3)) : ¬ Embeds (Shape.fork 2 1 1).tree (tail i) := by
    intro hi
    apply hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h1] using hi
  have hg (i : Fin (len-3)) : ¬ Embeds (Shape.fork 1 3 1).tree (tail i) := by
    intro hi
    apply hb.2 ⟨2,by omega⟩ (f i) (by change 2 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h2,Openings.ThirdPattern.tree] using hi
  have hh := Short131.suffix_bound tail ht hs hf hg
  omega

end WeakTree3
