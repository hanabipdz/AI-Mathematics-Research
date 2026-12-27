import Tree3CrownStructure

/-! Compare crowns with equal child sizes by extending their stem. -/
set_option maxHeartbeats 4000000
namespace WeakTree3
namespace RootedTree

theorem star_lca_of_terminal (T : RootedTree) (a u v : Fin T.n)
    (hu : Ancestor T a u) (hv : Ancestor T a v) (hn : u ≠ v)
    (ht : ∀ z, Ancestor T a z → z ≠ a → T.Leaf z) :
    IsLCA T a u v := by
  refine ⟨hu,hv,?_⟩
  intro z hzu hzv
  rcases T.common_ancestors_comparable hzu hu with hza|haz
  · exact hza
  · by_cases he : z = a
    · rw [he]; exact T.ancestor_refl _
    · have hzu' := ht z haz he u hzu
      have hzv' := ht z haz he v hzv
      exact False.elim (hn (hzu'.trans hzv'.symm))

theorem rankIn_bottom {n : Nat} (C : Finset (Fin n)) (u : Fin n) (hu : u ∈ C)
    (ht : ∀ v ∈ C, u.val ≤ v.val) : rankIn C u hu = 0 := by
  have hp := Finset.card_pos.mpr (show C.Nonempty from ⟨u,hu⟩)
  obtain ⟨v,hv,he⟩ := rankIn_surj C 0 hp
  have hl := (rankIn_le_iff C u v hu hv).mpr (ht v hv)
  omega

theorem blockMap_bottom {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card = D.card) (u : Fin n) (v : Fin m) (hu : u ∈ C) (hv : v ∈ D)
    (ht : ∀ x ∈ C, u.val ≤ x.val) (ht' : ∀ x ∈ D, v.val ≤ x.val) :
    (blockMap C D h.le ⟨u,hu⟩).val = v := by
  have hcu := rankIn_bottom C u hu ht
  have hdv := rankIn_bottom D v hv ht'
  let z := blockMap C D h.le ⟨u,hu⟩
  have hz : rankIn D z.val z.property = D.card-C.card+rankIn C u hu := by
    unfold rankIn
    have hsub : (⟨z.val, z.property⟩ : ↥D) =
        (D.orderIsoOfFin rfl) ⟨D.card - C.card + rankIn C u hu, by
          have := rankIn_lt C u hu; omega⟩ := by
      apply Subtype.ext
      simp only [z, blockMap]
    rw [hsub]
    exact congrArg Fin.val ((D.orderIsoOfFin rfl).symm_apply_apply
      ⟨D.card - C.card + rankIn C u hu, by have := rankIn_lt C u hu; omega⟩)
  have hh : rankIn D z.val z.property ≤ rankIn D v hv := by omega
  have hh' := (rankIn_le_iff D z.val v z.property hv).mp hh
  apply Fin.ext
  exact Nat.le_antisymm hh' (ht' z.val z.property)

structure CrownPartition (T : RootedTree) where
  w : Fin T.n
  a : Fin T.n
  b : Fin T.n
  C : Finset (Fin T.n)
  A : Finset (Fin T.n)
  B : Finset (Fin T.n)
  wm : w ∈ C
  am : a ∈ A
  bm : b ∈ B
  cover : ∀ u, u ∈ C ∨ u ∈ A ∨ u ∈ B
  ca : ∀ u, u ∈ C → u ∉ A
  cb : ∀ u, u ∈ C → u ∉ B
  ab : ∀ u, u ∈ A → u ∉ B
  top : ∀ u ∈ C, u.val ≤ w.val
  chain : ∀ u ∈ C, ∀ v ∈ C, (Ancestor T u v ↔ u.val ≤ v.val)
  belowA : ∀ u ∈ C, ∀ v ∈ A, Ancestor T u v
  belowB : ∀ u ∈ C, ∀ v ∈ B, Ancestor T u v
  rootA : ∀ u ∈ A, Ancestor T a u
  rootB : ∀ u ∈ B, Ancestor T b u
  leafA : ∀ u ∈ A, u ≠ a → T.Leaf u
  leafB : ∀ u ∈ B, u ≠ b → T.Leaf u
  lcaA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → u ≠ a → v ≠ a → IsLCA T a u v
  lcaB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → u ≠ b → v ≠ b → IsLCA T b u v
  lcaAB : ∀ u ∈ A, ∀ v ∈ B, IsLCA T w u v
  boundA : A.card ≤ 3
  boundB : B.card ≤ 3

namespace CrownPartition
variable {T : RootedTree}

theorem incAB (P : CrownPartition T) {u v : Fin T.n}
    (hu : u ∈ P.A) (hv : v ∈ P.B) : T.Incomp u v := by
  apply proper_lca_incomp (P.lcaAB u hu v hv)
  · intro he; exact P.ca _ P.wm (he.symm ▸ hu)
  · intro he; exact P.cb _ P.wm (he.symm ▸ hv)

theorem notAC (P : CrownPartition T) {u v : Fin T.n}
    (hu : u ∈ P.A) (hv : v ∈ P.C) : ¬ Ancestor T u v := by
  intro h
  have he := T.ancestor_antisymm h (P.belowA v hv u hu)
  exact P.ca _ hv (he ▸ hu)

theorem notBC (P : CrownPartition T) {u v : Fin T.n}
    (hu : u ∈ P.B) (hv : v ∈ P.C) : ¬ Ancestor T u v := by
  intro h
  have he := T.ancestor_antisymm h (P.belowB v hv u hu)
  exact P.cb _ hv (he ▸ hu)

theorem sizeA_pos (P : CrownPartition T) : 0 < P.A.card :=
  Finset.card_pos.mpr ⟨_,P.am⟩
theorem sizeB_pos (P : CrownPartition T) : 0 < P.B.card :=
  Finset.card_pos.mpr ⟨_,P.bm⟩

theorem embeds_of_counts (P : CrownPartition T) {U : RootedTree} (Q : CrownPartition U)
    (hc : P.C.card ≤ Q.C.card) (ha : P.A.card = Q.A.card)
    (hb : P.B.card = Q.B.card) : Embeds T U := by
  classical
  let f : Fin T.n → Fin U.n := fun u =>
    if h : u ∈ P.C then (blockMap P.C Q.C hc ⟨u,h⟩).val
    else if h' : u ∈ P.A then (blockMap P.A Q.A ha.le ⟨u,h'⟩).val
    else (blockMap P.B Q.B hb.le ⟨u,((P.cover u).resolve_left h).resolve_left h'⟩).val
  have fc (u) (hu : u ∈ P.C) : f u = (blockMap P.C Q.C hc ⟨u,hu⟩).val := by
    simp [f,hu]
  have fa (u) (hu : u ∈ P.A) : f u = (blockMap P.A Q.A ha.le ⟨u,hu⟩).val := by
    have hn : u ∉ P.C := fun hh => P.ca _ hh hu
    simp [f,hn,hu]
  have fb (u) (hu : u ∈ P.B) : f u = (blockMap P.B Q.B hb.le ⟨u,hu⟩).val := by
    have hn : u ∉ P.C := fun hh => P.cb _ hh hu
    have hn' : u ∉ P.A := fun hh => P.ab _ hh hu
    simp [f,hn,hn']
  have mc (u) (hu : u ∈ P.C) : f u ∈ Q.C := by
    rw [fc u hu]; exact (blockMap P.C Q.C hc ⟨u,hu⟩).property
  have ma (u) (hu : u ∈ P.A) : f u ∈ Q.A := by
    rw [fa u hu]; exact (blockMap P.A Q.A ha.le ⟨u,hu⟩).property
  have mb (u) (hu : u ∈ P.B) : f u ∈ Q.B := by
    rw [fb u hu]; exact (blockMap P.B Q.B hb.le ⟨u,hu⟩).property
  have fw : f P.w = Q.w := by
    rw [fc _ P.wm]
    exact blockMap_top _ _ _ _ _ P.wm Q.wm P.top Q.top
  have fA : f P.a = Q.a := by
    rw [fa _ P.am]
    exact blockMap_bottom _ _ ha _ _ P.am Q.am
      (fun u hu => T.ancestor_le (P.rootA u hu)) (fun u hu => U.ancestor_le (Q.rootA u hu))
  have fB : f P.b = Q.b := by
    rw [fb _ P.bm]
    exact blockMap_bottom _ _ hb _ _ P.bm Q.bm
      (fun u hu => T.ancestor_le (P.rootB u hu)) (fun u hu => U.ancestor_le (Q.rootB u hu))
  have fi : Function.Injective f := by
    intro u v he
    rcases P.cover u with hu|hu|hu <;> rcases P.cover v with hv|hv|hv
    · rw [fc u hu,fc v hv] at he
      exact congrArg Subtype.val (blockMap_injective _ _ hc (Subtype.ext he))
    · exact False.elim (Q.ca _ (mc u hu) (he.symm ▸ ma v hv))
    · exact False.elim (Q.cb _ (mc u hu) (he.symm ▸ mb v hv))
    · exact False.elim (Q.ca _ (mc v hv) (he ▸ ma u hu))
    · rw [fa u hu,fa v hv] at he
      exact congrArg Subtype.val (blockMap_injective _ _ ha.le (Subtype.ext he))
    · exact False.elim (Q.ab _ (ma u hu) (he.symm ▸ mb v hv))
    · exact False.elim (Q.cb _ (mc v hv) (he ▸ mb u hu))
    · exact False.elim (Q.ab _ (ma v hv) (he ▸ mb u hu))
    · rw [fb u hu,fb v hv] at he
      exact congrArg Subtype.val (blockMap_injective _ _ hb.le (Subtype.ext he))
  have fo : ∀ u v, Ancestor T u v → Ancestor U (f u) (f v) := by
    intro u v huv
    rcases P.cover u with hu|hu|hu <;> rcases P.cover v with hv|hv|hv
    · apply (Q.chain _ (mc u hu) _ (mc v hv)).mpr
      have hh : (⟨u,hu⟩ : ↥P.C) ≤ ⟨v,hv⟩ := (P.chain u hu v hv).mp huv
      have hh' := (blockMap_le_iff _ _ hc _ _).mpr hh
      rw [fc u hu,fc v hv]
      exact hh'
    · exact Q.belowA _ (mc u hu) _ (ma v hv)
    · exact Q.belowB _ (mc u hu) _ (mb v hv)
    · exact False.elim (P.notAC hu hv huv)
    · by_cases he : u = P.a
      · rw [he,fA]; exact Q.rootA _ (ma v hv)
      · have hvu := P.leafA u hu he v huv
        rw [hvu]; exact U.ancestor_refl _
    · exact False.elim ((P.incAB hu hv).1 huv)
    · exact False.elim (P.notBC hu hv huv)
    · exact False.elim ((P.incAB hv hu).2 huv)
    · by_cases he : u = P.b
      · rw [he,fB]; exact Q.rootB _ (mb v hv)
      · have hvu := P.leafB u hu he v huv
        rw [hvu]; exact U.ancestor_refl _
  apply embeds_of_order_and_incomp f fi fo
  intro w u v hw hi
  have nuv := incomp_ne hi
  rcases P.cover u with hu|hu|hu
  · rcases P.cover v with hv|hv|hv
    · rcases le_total u.val v.val with h|h
      · exact False.elim (hi.1 ((P.chain u hu v hv).mpr h))
      · exact False.elim (hi.2 ((P.chain v hv u hu).mpr h))
    · exact False.elim (hi.1 (P.belowA u hu v hv))
    · exact False.elim (hi.1 (P.belowB u hu v hv))
  · rcases P.cover v with hv|hv|hv
    · exact False.elim (hi.2 (P.belowA v hv u hu))
    · have h1 : u ≠ P.a := fun h => hi.1 (h.symm ▸ P.rootA v hv)
      have h2 : v ≠ P.a := fun h => hi.2 (h.symm ▸ P.rootA u hu)
      have he := T.lca_unique hw (P.lcaA u hu v hv nuv h1 h2)
      have h1' : f u ≠ Q.a := fun h => h1 (fi (h.trans fA.symm))
      have h2' : f v ≠ Q.a := fun h => h2 (fi (h.trans fA.symm))
      rw [he,fA]
      exact Q.lcaA _ (ma u hu) _ (ma v hv) (fun h => nuv (fi h)) h1' h2'
    · have he := T.lca_unique hw (P.lcaAB u hu v hv)
      rw [he,fw]
      exact Q.lcaAB _ (ma u hu) _ (mb v hv)
  · rcases P.cover v with hv|hv|hv
    · exact False.elim (hi.2 (P.belowB v hv u hu))
    · have he := T.lca_unique hw (lca_symm (P.lcaAB v hv u hu))
      rw [he,fw]
      exact lca_symm (Q.lcaAB _ (ma v hv) _ (mb u hu))
    · have h1 : u ≠ P.b := fun h => hi.1 (h.symm ▸ P.rootB v hv)
      have h2 : v ≠ P.b := fun h => hi.2 (h.symm ▸ P.rootB u hu)
      have he := T.lca_unique hw (P.lcaB u hu v hv nuv h1 h2)
      have h1' : f u ≠ Q.b := fun h => h1 (fi (h.trans fB.symm))
      have h2' : f v ≠ Q.b := fun h => h2 (fi (h.trans fB.symm))
      rw [he,fB]
      exact Q.lcaB _ (mb u hu) _ (mb v hv) (fun h => nuv (fi h)) h1' h2'

end CrownPartition

theorem exists_first_branch (T : RootedTree) (h : ∃ w, T.Branch w) :
    ∃ w, T.Branch w ∧ ∀ u, Ancestor T u w → u ≠ w → ¬ T.Branch u := by
  classical
  let S := Finset.univ.filter (fun u => T.Branch u)
  have hn : S.Nonempty := by obtain ⟨w,hw⟩ := h; exact ⟨w,by simp [S,hw]⟩
  let w := S.min' hn
  have hw : T.Branch w := (Finset.mem_filter.mp (Finset.min'_mem S hn)).2
  refine ⟨w,hw,?_⟩
  intro u huw hn' hu
  have hh : w ≤ u := Finset.min'_le S u (by simp [S,hu])
  have hh' := strict_ancestor_val T huw hn'
  change w.val ≤ u.val at hh
  omega

theorem first_branch_comparable (T : RootedTree) {w : Fin T.n}
    (hm : ∀ u, Ancestor T u w → u ≠ w → ¬ T.Branch u) (u : Fin T.n) :
    Ancestor T u w ∨ Ancestor T w u := by
  by_cases h : Ancestor T u w
  · exact Or.inl h
  by_cases h' : Ancestor T w u
  · exact Or.inr h'
  obtain ⟨z,hz⟩ := T.lca_exists w u
  obtain ⟨hzw,hzu⟩ := lca_proper_of_incomp hz ⟨h',h⟩
  exact False.elim (hm z hz.1 hzw ⟨w,u,hzw,hzu,hz⟩)

noncomputable def crownPartition (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 3 1).tree T)
    (w a b : Fin T.n) (hw : T.Branch w)
    (hm : ∀ u, Ancestor T u w → u ≠ w → ¬ T.Branch u)
    (ha : a ∈ T.children w) (hb : b ∈ T.children w) (hab : a ≠ b) :
    CrownPartition T := by
  classical
  obtain ⟨ha0,hpa⟩ := (T.mem_children a w).mp ha
  obtain ⟨hb0,hpb⟩ := (T.mem_children b w).mp hb
  have hwa : Ancestor T w a := by rw [← hpa]; exact T.parent_ancestor a
  have hwb : Ancestor T w b := by rw [← hpb]; exact T.parent_ancestor b
  have nwa : w ≠ a := by
    intro he
    exact T.child_parent_ne ha0 (hpa.trans he)
  have nwb : w ≠ b := by
    intro he
    exact T.child_parent_ne hb0 (hpb.trans he)
  have hl : IsLCA T w a b := by
    simpa only [hpa] using T.siblings_lca (hpa.trans hpb.symm) hab
  have hi := proper_lca_incomp hl nwa nwb
  let C := Finset.univ.filter (fun u => Ancestor T u w)
  let A := Finset.univ.filter (fun u => Ancestor T a u)
  let B := Finset.univ.filter (fun u => Ancestor T b u)
  have hc (u) : u ∈ C ↔ Ancestor T u w := by simp [C]
  have ha' (u) : u ∈ A ↔ Ancestor T a u := by simp [A]
  have hb' (u) : u ∈ B ↔ Ancestor T b u := by simp [B]
  have hta (u) (hu : u ∈ A) (hn : u ≠ a) : T.Leaf u :=
    T.child_desc_leaf hf hw ha ((ha' _).mp hu) hn
  have htb (u) (hu : u ∈ B) (hn : u ≠ b) : T.Leaf u :=
    T.child_desc_leaf hf hw hb ((hb' _).mp hu) hn
  have hca (u) (hu : u ∈ C) : u ∉ A := by
    intro hv
    have haw := T.ancestor_trans ((ha' _).mp hv) ((hc _).mp hu)
    exact nwa (T.ancestor_antisymm hwa haw)
  have hcb (u) (hu : u ∈ C) : u ∉ B := by
    intro hv
    have hbw := T.ancestor_trans ((hb' _).mp hv) ((hc _).mp hu)
    exact nwb (T.ancestor_antisymm hwb hbw)
  have hab' (u) (hu : u ∈ A) : u ∉ B := by
    intro hv
    rcases T.common_ancestors_comparable ((ha' _).mp hu) ((hb' _).mp hv) with h|h
    · exact hi.1 h
    · exact hi.2 h
  refine ⟨w,a,b,C,A,B,(hc _).mpr (T.ancestor_refl _),
    (ha' _).mpr (T.ancestor_refl _),(hb' _).mpr (T.ancestor_refl _),
    ?_,hca,hcb,hab',?_,?_,?_,?_,?_,?_,hta,htb,?_,?_,?_,?_,?_⟩
  · intro u
    rcases T.first_branch_comparable hm u with hu|hu
    · exact Or.inl ((hc _).mpr hu)
    · by_cases he : w = u
      · exact Or.inl ((hc _).mpr (by rw [← he]; exact T.ancestor_refl _))
      · obtain ⟨c,hcw,hcu⟩ := T.child_on_path hu he
        by_cases hca' : c = a
        · exact Or.inr (Or.inl ((ha' _).mpr (by rw [← hca']; exact hcu)))
        by_cases hcb' : c = b
        · exact Or.inr (Or.inr ((hb' _).mpr (by rw [← hcb']; exact hcu)))
        exact False.elim (hs (T.star_of_three_children w a b c ha hb hcw hab
          (Ne.symm hca') (Ne.symm hcb')))
  · intro u hu
    exact T.ancestor_le ((hc _).mp hu)
  · intro u hu v hv
    exact ancestor_iff_le_of_common ((hc _).mp hu) ((hc _).mp hv)
  · intro u hu v hv
    exact T.ancestor_trans (T.ancestor_trans ((hc _).mp hu) hwa) ((ha' _).mp hv)
  · intro u hu v hv
    exact T.ancestor_trans (T.ancestor_trans ((hc _).mp hu) hwb) ((hb' _).mp hv)
  · intro u hu
    exact (ha' _).mp hu
  · intro u hu
    exact (hb' _).mp hu
  · intro u hu v hv hn hna hnb
    apply T.star_lca_of_terminal a u v ((ha' _).mp hu) ((ha' _).mp hv) hn
    intro z hz hnz
    exact hta z ((ha' _).mpr hz) hnz
  · intro u hu v hv hn hna hnb
    apply T.star_lca_of_terminal b u v ((hb' _).mp hu) ((hb' _).mp hv) hn
    intro z hz hnz
    exact htb z ((hb' _).mpr hz) hnz
  · intro u hu v hv
    have hl' := lca_extend_left hl nwa ((ha' _).mp hu)
    exact lca_extend_right hl' nwb ((hb' _).mp hv)
  · exact T.child_desc_card hs hf hw ha
  · exact T.child_desc_card hs hf hw hb

noncomputable def crownPartitionOfBranch (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 3 1).tree T)
    (h : ∃ w, T.Branch w) : CrownPartition T := by
  classical
  let w := Classical.choose (T.exists_first_branch h)
  have hw := (Classical.choose_spec (T.exists_first_branch h)).1
  have hm := (Classical.choose_spec (T.exists_first_branch h)).2
  let a := Classical.choose (T.branch_child_pair hw)
  let b := Classical.choose (Classical.choose_spec (T.branch_child_pair hw))
  have hh := Classical.choose_spec (Classical.choose_spec (T.branch_child_pair hw))
  exact T.crownPartition hs hf w a b hw hm hh.1 hh.2.1 hh.2.2

end RootedTree
end WeakTree3
