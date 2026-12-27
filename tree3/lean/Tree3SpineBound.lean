import Tree3Spine

/-! Count the shallow exceptions and the four deep spine families. -/
set_option maxHeartbeats 5000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3

noncomputable def RootedTree.spinePartitionOfDeep (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 0 3 2).tree T)
    (hd : ¬ ∀ v, T.parent (T.parent (T.parent v)) = T.root) :
    T.SpinePartition := by
  classical
  have he : Nonempty T.SpinePartition := by
    obtain ⟨s,t,z,x,hsc,hst,nst,htz,ntz,hzx,nzx,hx,hle,hat⟩ :=
      T.deep_spine_exists hs hf hg hd
    have hsx := T.ancestor_trans (T.ancestor_trans hst htz) hzx
    have hsn : s ≠ x := by
      have h1 := strict_ancestor_val T hst nst
      have h2 := T.ancestor_le (T.ancestor_trans htz hzx)
      intro h
      have := congrArg Fin.val h
      omega
    exact ⟨T.spinePartition hsc hsx hsn hle hat
      (fun hu hv hn hn' hn'' => T.off_spine_unique hs hu hv hn hn' hn'' hle)⟩
  exact Classical.choice he

-- The index of the i-th retained term is at most i plus the number
-- of deleted terms.
theorem strictMono_val_bound {k n : Nat} (f : Fin k → Fin n) (hf : StrictMono f)
    (i : Fin k) : (f i).val ≤ i.val+(n-k) := by
  have gap : ∀ d a : Nat, ∀ h : a+d < k,
      (f ⟨a,by omega⟩).val+d ≤ (f ⟨a+d,h⟩).val := by
    intro d
    induction d with
    | zero => intro a h; simp
    | succ d ih =>
      intro a h
      have hh := ih a (by omega)
      have hh' := hf (show (⟨a+d,by omega⟩ : Fin k) < ⟨a+(d+1),h⟩ by
        change a+d < a+(d+1)
        omega)
      change (f ⟨a+d,by omega⟩).val < (f ⟨a+(d+1),h⟩).val at hh'
      change (f ⟨a,by omega⟩).val + (d+1) ≤ (f ⟨a+(d+1),h⟩).val
      omega
  have hh := gap (k-1-i.val) i.val (by have := i.isLt; omega)
  have hh' := (f ⟨i.val+(k-1-i.val),by have := i.isLt; omega⟩).isLt
  change (f i).val + (k-1-i.val) ≤ _ at hh
  have := i.isLt
  omega

theorem starForkThirdBound_f032 : StarForkThirdBound .f032 := by
  classical
  intro len seq hb hl h0 h1 h2
  let f : Fin (len-3) → Fin len := fun i => ⟨i.val+3,by have := i.isLt; omega⟩
  let tail : Fin (len-3) → RootedTree := seq ∘ f
  have hsize (i : Fin (len-3)) : (tail i).n ≤ 7+i.val := by
    have hh := hb.1 (f i)
    change (seq (f i)).n ≤ i.val+3+4 at hh
    change (seq (f i)).n ≤ 7+i.val
    omega
  have hs (i : Fin (len-3)) : ¬ Embeds Shape.star3.tree (tail i) := by
    intro hi
    apply hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h0] using hi
  have hfork (i : Fin (len-3)) : ¬ Embeds (Shape.fork 2 1 1).tree (tail i) := by
    intro hi
    apply hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h1] using hi
  have hg (i : Fin (len-3)) : ¬ Embeds (Shape.fork 0 3 2).tree (tail i) := by
    intro hi
    apply hb.2 ⟨2,by omega⟩ (f i) (by change 2 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h2,Openings.ThirdPattern.tree] using hi
  let shallow : Fin (len-3) → Prop := fun i =>
    ∀ v, (tail i).parent ((tail i).parent ((tail i).parent v)) = (tail i).root
  let a : Finset (Fin (len-3)) := Finset.univ.filter shallow
  let b : Finset (Fin (len-3)) := Finset.univ.filter (fun i => ¬ shallow i)
  have ha (i) : i ∈ a ↔ shallow i := by simp [a]
  have hb' (i) : i ∈ b ↔ ¬ shallow i := by simp [b]
  have hab : a.card+b.card = len-3 := by
    have hd : Disjoint a b := Finset.disjoint_left.mpr (by
      intro i hi hj
      exact (hb' i).mp hj ((ha i).mp hi))
    have he : a ∪ b = Finset.univ := by
      ext i
      simp only [Finset.mem_union,Finset.mem_univ,iff_true,ha,hb']
      exact em _
    rw [← Finset.card_union_of_disjoint hd,he,Finset.card_univ,Fintype.card_fin]
  let M := 16*(15 : Nat).factorial
  have hsmall (i : ↥a) : (tail i.val).n ≤ 15 :=
    (tail i.val).size_of_parent_three (hs _) ((ha _).mp i.property)
  let enc : ↥a → Openings.BoundedCode 15 := fun i =>
    Openings.boundedEncode 15 (tail i.val) (hsmall i)
  have henc : Function.Injective enc := by
    intro i j he
    have ht : tail i.val = tail j.val := by
      have hh := congrArg Openings.boundedDecode he
      simpa only [enc,Openings.boundedDecode_encode] using hh
    apply Subtype.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij|hji
    · exact hb.2 _ _ (show f i.val < f j.val by
        change i.val.val+3 < j.val.val+3
        have : i.val.val < j.val.val := hij
        omega) (by change Embeds (tail i.val) (tail j.val); rw [ht]; exact embeds_refl _)
    · exact hb.2 _ _ (show f j.val < f i.val by
        change j.val.val+3 < i.val.val+3
        have : j.val.val < i.val.val := hji
        omega) (by change Embeds (tail j.val) (tail i.val); rw [ht]; exact embeds_refl _)
  have hca : a.card ≤ M := by
    have hh := Fintype.card_le_of_injective enc henc
    rw [Fintype.card_coe] at hh
    exact hh.trans (Openings.boundedCode_card 15)
  let g : Fin b.card → Fin (len-3) := fun i => ((b.orderIsoOfFin rfl) i).val
  have hgm : StrictMono g := by
    intro i j hij
    exact (b.orderIsoOfFin rfl).strictMono hij
  have hgmem (i : Fin b.card) : g i ∈ b := ((b.orderIsoOfFin rfl) i).property
  have hgshift (i : Fin b.card) : (g i).val ≤ i.val+M := by
    have hh := strictMono_val_bound g hgm i
    omega
  let P (i : Fin b.card) : (tail (g i)).SpinePartition :=
    (tail (g i)).spinePartitionOfDeep (hs _) (hfork _) (hg _) ((hb' _).mp (hgmem i))
  let tag := fun i => 2*(P i).A.card+(P i).B.card
  let level := fun i => (P i).C.card
  have htag (i) : tag i < 4 := by
    have h1 := (P i).boundA
    have h2 := (P i).boundB
    dsimp only [tag]
    omega
  have hcost (i : Fin b.card) : tag i+level i ≤ (10+M)+i.val := by
    have h1 := (P i).boundA
    have h2 := (P i).boundB
    have h3 := Finset.card_le_univ (P i).C
    simp only [Fintype.card_fin] at h3
    have h4 := hsize (g i)
    have h5 := hgshift i
    dsimp only [tag,level]
    omega
  have hdesc (i j : Fin b.card) (hij : i < j) (he : tag i = tag j) :
      level j < level i := by
    by_contra hn
    have hi := (P i).boundA
    have hj := (P j).boundA
    have hi' := (P i).boundB
    have hj' := (P j).boundB
    have ha : (P i).A.card ≤ (P j).A.card := by
      dsimp only [tag] at he
      omega
    have hb'' : (P i).B.card ≤ (P j).B.card := by
      dsimp only [tag] at he
      omega
    have hc : (P i).C.card ≤ (P j).C.card := by
      change level i ≤ level j
      omega
    exact hb.2 (f (g i)) (f (g j)) (by
      change (g i).val+3 < (g j).val+3
      have hh : (g i).val < (g j).val := hgm hij
      omega) ((P i).embeds_of_counts (P j) hc ha hb'')
  have hh := colored_desc_bound tag level htag hcost hdesc
  have hn : (10+M+1)*2^(4 : Nat)+M+3 ≤ TargetBound := by
    dsimp only [M,TargetBound]
    norm_num
  omega

end WeakTree3
