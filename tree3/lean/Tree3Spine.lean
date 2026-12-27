import Tree3SpineStructure

/-! Order-preserving maps of a spine with up to two attached leaves. -/
set_option maxHeartbeats 5000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

noncomputable def headMap {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card ≤ D.card) (u : ↥C) : ↥D :=
  (D.orderIsoOfFin rfl) ⟨rankIn C u.val u.property,by
    have hh := rankIn_lt C u.val u.property
    omega⟩

theorem headMap_rank {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card ≤ D.card) (u : ↥C) :
    rankIn D (headMap C D h u).val (headMap C D h u).property = rankIn C u.val u.property := by
  unfold rankIn
  have hsub : (⟨(headMap C D h u).val, (headMap C D h u).property⟩ : ↥D) =
      (D.orderIsoOfFin rfl) ⟨rankIn C u.val u.property, by
        have := rankIn_lt C u.val u.property; omega⟩ := by
    apply Subtype.ext
    simp only [headMap]
  rw [hsub]
  exact congrArg Fin.val ((D.orderIsoOfFin rfl).symm_apply_apply
    ⟨rankIn C u.val u.property, by have := rankIn_lt C u.val u.property; omega⟩)

theorem headMap_le_iff {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card ≤ D.card) (u v : ↥C) :
    headMap C D h u ≤ headMap C D h v ↔ u ≤ v := by
  change (headMap C D h u).val.val ≤ (headMap C D h v).val.val ↔ u.val.val ≤ v.val.val
  have hh := rankIn_le_iff D _ _ (headMap C D h u).property (headMap C D h v).property
  rw [headMap_rank,headMap_rank] at hh
  exact hh.symm.trans (rankIn_le_iff C _ _ u.property v.property)

theorem headMap_injective {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card ≤ D.card) : Function.Injective (headMap C D h) := by
  intro u v he
  exact le_antisymm ((headMap_le_iff C D h u v).mp (le_of_eq he))
    ((headMap_le_iff C D h v u).mp (le_of_eq he.symm))

theorem headMap_at {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card ≤ D.card) (u : Fin n) (v : Fin m) (hu : u ∈ C) (hv : v ∈ D)
    (he : rankIn C u hu = rankIn D v hv) : (headMap C D h ⟨u,hu⟩).val = v := by
  have hh := headMap_rank C D h ⟨u,hu⟩
  have h1 := (rankIn_le_iff D _ v (headMap C D h ⟨u,hu⟩).property hv).mp
    (show rankIn D _ _ ≤ rankIn D v hv by rw [hh,he])
  have h2 := (rankIn_le_iff D v _ hv (headMap C D h ⟨u,hu⟩).property).mp
    (show rankIn D v hv ≤ rankIn D _ _ by rw [hh,he])
  exact Fin.ext (Nat.le_antisymm h1 h2)

theorem rankIn_second {n : Nat} (C : Finset (Fin n)) (r s : Fin n)
    (hr : r ∈ C) (hs : s ∈ C) (hrs : r.val < s.val)
    (hmin : ∀ v ∈ C, r.val ≤ v.val)
    (hsecond : ∀ v ∈ C, v.val < s.val → v = r) :
    rankIn C s hs = 1 := by
  have h0 := rankIn_bottom C r hr hmin
  have hlt := rankIn_lt C s hs
  have hsr : ¬ rankIn C s hs ≤ rankIn C r hr :=
    fun h => by have hh := (rankIn_le_iff C s r hs hr).mp h; omega
  by_contra hn
  obtain ⟨v,hv,hv'⟩ := rankIn_surj C 1 (by omega)
  have hvlt : v.val < s.val := by
    have hh := (rankIn_le_iff C v s hv hs).mp (by omega)
    have hn' : v ≠ s := by
      intro he
      subst v
      omega
    have hh' : v.val ≠ s.val := fun he => hn' (Fin.ext he)
    omega
  have he := hsecond v hv hvlt
  subst v
  omega

structure SpinePartition (T : RootedTree) where
  s : Fin T.n
  C : Finset (Fin T.n)
  A : Finset (Fin T.n)
  B : Finset (Fin T.n)
  sr : s ≠ T.root
  rm : T.root ∈ C
  sm : s ∈ C
  rankS : rankIn C s sm = 1
  cover : ∀ u, u ∈ C ∨ u ∈ A ∨ u ∈ B
  ca : ∀ u, u ∈ C → u ∉ A
  cb : ∀ u, u ∈ C → u ∉ B
  ab : ∀ u, u ∈ A → u ∉ B
  chain : ∀ u ∈ C, ∀ v ∈ C, (Ancestor T u v ↔ u.val ≤ v.val)
  sb : ∀ u ∈ B, Ancestor T s u
  la : ∀ u ∈ A, T.Leaf u
  lb : ∀ u ∈ B, T.Leaf u
  lcaCA : ∀ c ∈ C, c ≠ T.root → ∀ a ∈ A, IsLCA T T.root c a
  lcaCB : ∀ c ∈ C, c ≠ T.root → c ≠ s → ∀ b ∈ B, IsLCA T s c b
  lcaAB : ∀ a ∈ A, ∀ b ∈ B, IsLCA T T.root a b
  boundA : A.card ≤ 1
  boundB : B.card ≤ 1

namespace SpinePartition
variable {T : RootedTree}

theorem embeds_of_counts (P : SpinePartition T) {U : RootedTree} (Q : SpinePartition U)
    (hc : P.C.card ≤ Q.C.card) (ha : P.A.card ≤ Q.A.card)
    (hb : P.B.card ≤ Q.B.card) : Embeds T U := by
  classical
  let f : Fin T.n → Fin U.n := fun u =>
    if h : u ∈ P.C then (headMap P.C Q.C hc ⟨u,h⟩).val
    else if h' : u ∈ P.A then (blockMap P.A Q.A ha ⟨u,h'⟩).val
    else (blockMap P.B Q.B hb ⟨u,((P.cover u).resolve_left h).resolve_left h'⟩).val
  have fc (u) (hu : u ∈ P.C) : f u = (headMap P.C Q.C hc ⟨u,hu⟩).val := by
    simp [f,hu]
  have fa (u) (hu : u ∈ P.A) : f u = (blockMap P.A Q.A ha ⟨u,hu⟩).val := by
    have hn : u ∉ P.C := fun h => P.ca _ h hu
    simp [f,hn,hu]
  have fb (u) (hu : u ∈ P.B) : f u = (blockMap P.B Q.B hb ⟨u,hu⟩).val := by
    have hn : u ∉ P.C := fun h => P.cb _ h hu
    have hn' : u ∉ P.A := fun h => P.ab _ h hu
    simp [f,hn,hn']
  have mc (u) (hu : u ∈ P.C) : f u ∈ Q.C := by
    rw [fc u hu]; exact (headMap P.C Q.C hc ⟨u,hu⟩).property
  have ma (u) (hu : u ∈ P.A) : f u ∈ Q.A := by
    rw [fa u hu]; exact (blockMap P.A Q.A ha ⟨u,hu⟩).property
  have mb (u) (hu : u ∈ P.B) : f u ∈ Q.B := by
    rw [fb u hu]; exact (blockMap P.B Q.B hb ⟨u,hu⟩).property
  have fr : f T.root = U.root := by
    rw [fc _ P.rm]
    apply headMap_at
    rw [rankIn_bottom P.C _ P.rm (fun _ _ => Nat.zero_le _),
      rankIn_bottom Q.C _ Q.rm (fun _ _ => Nat.zero_le _)]
  have fs : f P.s = Q.s := by
    rw [fc _ P.sm]
    apply headMap_at
    rw [P.rankS,Q.rankS]
  have fi : Function.Injective f := by
    intro u v he
    rcases P.cover u with hu|hu|hu <;> rcases P.cover v with hv|hv|hv
    · rw [fc u hu,fc v hv] at he
      exact congrArg Subtype.val (headMap_injective _ _ hc (Subtype.ext he))
    · exact False.elim (Q.ca _ (mc u hu) (he.symm ▸ ma v hv))
    · exact False.elim (Q.cb _ (mc u hu) (he.symm ▸ mb v hv))
    · exact False.elim (Q.ca _ (mc v hv) (he ▸ ma u hu))
    · rw [fa u hu,fa v hv] at he
      exact congrArg Subtype.val (blockMap_injective _ _ ha (Subtype.ext he))
    · exact False.elim (Q.ab _ (ma u hu) (he.symm ▸ mb v hv))
    · exact False.elim (Q.cb _ (mc v hv) (he ▸ mb u hu))
    · exact False.elim (Q.ab _ (ma v hv) (he ▸ mb u hu))
    · rw [fb u hu,fb v hv] at he
      exact congrArg Subtype.val (blockMap_injective _ _ hb (Subtype.ext he))
  have fo : ∀ u v, Ancestor T u v → Ancestor U (f u) (f v) := by
    intro u v huv
    rcases P.cover u with hu|hu|hu <;> rcases P.cover v with hv|hv|hv
    · apply (Q.chain _ (mc u hu) _ (mc v hv)).mpr
      have hh : (⟨u,hu⟩ : ↥P.C) ≤ ⟨v,hv⟩ := (P.chain u hu v hv).mp huv
      have hh' := (headMap_le_iff _ _ hc _ _).mpr hh
      rw [fc u hu,fc v hv]
      exact hh'
    · by_cases he : u = T.root
      · rw [he,fr]; exact U.root_ancestor _
      · have hbad : T.root = u := T.lca_unique
          (P.lcaCA u hu he v hv) (T.lca_self huv)
        have he' : u = T.root := hbad.symm
        exact False.elim (he he')
    · by_cases he : u = T.root
      · rw [he,fr]; exact U.root_ancestor _
      · by_cases he' : u = P.s
        · rw [he',fs]; exact Q.sb _ (mb v hv)
        · have hl := P.lcaCB u hu he he' v hv
          have hh : P.s = u := T.lca_unique hl (T.lca_self huv)
          exact False.elim (he' hh.symm)
    · have he : v = u := P.la u hu v huv
      subst v; exact U.ancestor_refl _
    · have he : v = u := P.la u hu v huv
      subst v; exact U.ancestor_refl _
    · have he : v = u := P.la u hu v huv
      subst v; exact U.ancestor_refl _
    · have he : v = u := P.lb u hu v huv
      subst v; exact U.ancestor_refl _
    · have he : v = u := P.lb u hu v huv
      subst v; exact U.ancestor_refl _
    · have he : v = u := P.lb u hu v huv
      subst v; exact U.ancestor_refl _
  apply embeds_of_order_and_incomp f fi fo
  intro w u v hw hi
  rcases P.cover u with hu|hu|hu <;> rcases P.cover v with hv|hv|hv
  · rcases le_total u.val v.val with h|h
    · exact False.elim (hi.1 ((P.chain u hu v hv).mpr h))
    · exact False.elim (hi.2 ((P.chain v hv u hu).mpr h))
  · have hn : u ≠ T.root := by
      intro he; exact hi.1 (by rw [he]; exact T.root_ancestor _)
    have hl := P.lcaCA u hu hn v hv
    have he := T.lca_unique hw hl
    rw [he,fr]
    exact Q.lcaCA _ (mc u hu) (by
      intro h; exact hn (fi (h.trans fr.symm))) _ (ma v hv)
  · have hn : u ≠ T.root := by
      intro he; exact hi.1 (by rw [he]; exact T.root_ancestor _)
    have hn' : u ≠ P.s := by
      intro he; exact hi.1 (by rw [he]; exact P.sb v hv)
    have he := T.lca_unique hw (P.lcaCB u hu hn hn' v hv)
    rw [he,fs]
    exact Q.lcaCB _ (mc u hu) (by
      intro h; exact hn (fi (h.trans fr.symm))) (by
      intro h; exact hn' (fi (h.trans fs.symm))) _ (mb v hv)
  · have hn : v ≠ T.root := by
      intro he; exact hi.2 (by rw [he]; exact T.root_ancestor _)
    have he := T.lca_unique hw (lca_symm (P.lcaCA v hv hn u hu))
    rw [he,fr]
    exact lca_symm (Q.lcaCA _ (mc v hv) (by
      intro h; exact hn (fi (h.trans fr.symm))) _ (ma u hu))
  · have hh := P.boundA
    have he : u = v := Finset.card_le_one.mp hh u hu v hv
    exact False.elim (hi.1 (by rw [he]; exact T.ancestor_refl _))
  · have he := T.lca_unique hw (P.lcaAB u hu v hv)
    rw [he,fr]
    exact Q.lcaAB _ (ma u hu) _ (mb v hv)
  · have hn : v ≠ T.root := by
      intro he; exact hi.2 (by rw [he]; exact T.root_ancestor _)
    have hn' : v ≠ P.s := by
      intro he; exact hi.2 (by rw [he]; exact P.sb u hu)
    have he := T.lca_unique hw (lca_symm (P.lcaCB v hv hn hn' u hu))
    rw [he,fs]
    exact lca_symm (Q.lcaCB _ (mc v hv) (by
      intro h; exact hn (fi (h.trans fr.symm))) (by
      intro h; exact hn' (fi (h.trans fs.symm))) _ (mb u hu))
  · have he := T.lca_unique hw (lca_symm (P.lcaAB v hv u hu))
    rw [he,fr]
    exact lca_symm (Q.lcaAB _ (ma v hv) _ (mb u hu))
  · have he : u = v := Finset.card_le_one.mp P.boundB u hu v hv
    exact False.elim (hi.1 (by rw [he]; exact T.ancestor_refl _))

end SpinePartition

theorem child_below_on_spine (T : RootedTree) {s x c : Fin T.n}
    (hs : s ∈ T.children T.root) (hsx : Ancestor T s x)
    (hcx : Ancestor T c x) (hc : c ≠ T.root) : Ancestor T s c := by
  rcases T.common_ancestors_comparable hsx hcx with h|h
  · exact h
  · by_cases he : c = s
    · rw [he]; exact T.ancestor_refl _
    · have hh := T.ancestor_to_parent h he
      rw [((T.mem_children s T.root).mp hs).2] at hh
      exact False.elim (hc (T.ancestor_antisymm hh (T.root_ancestor _)))

noncomputable def spinePartition (T : RootedTree) {s x : Fin T.n}
    (hs : s ∈ T.children T.root) (hsx : Ancestor T s x) (hsnx : s ≠ x)
    (hleaf : ∀ u, ¬ Ancestor T u x → T.Leaf u)
    (hattach : ∀ u, ¬ Ancestor T u x → IsLCA T T.root x u ∨ IsLCA T s x u)
    (hunique : ∀ {w u v}, IsLCA T w x u → IsLCA T w x v →
      w ≠ x → w ≠ u → w ≠ v → u = v) :
    SpinePartition T := by
  classical
  have hs0 : s ≠ T.root := ((T.mem_children s T.root).mp hs).1
  have hrs := T.root_ancestor s
  have hrx := T.root_ancestor x
  let C := Finset.univ.filter (fun u => Ancestor T u x)
  let A := Finset.univ.filter (fun u => ¬ Ancestor T u x ∧ IsLCA T T.root x u)
  let B := Finset.univ.filter (fun u => ¬ Ancestor T u x ∧ IsLCA T s x u)
  have hc (u) : u ∈ C ↔ Ancestor T u x := by simp [C]
  have ha (u) : u ∈ A ↔ ¬ Ancestor T u x ∧ IsLCA T T.root x u := by simp [A]
  have hb (u) : u ∈ B ↔ ¬ Ancestor T u x ∧ IsLCA T s x u := by simp [B]
  have hr : T.root ∈ C := (hc _).mpr hrx
  have hm : s ∈ C := (hc _).mpr hsx
  have hrnx : T.root ≠ x := by
    intro he
    have hh := T.ancestor_le hsx
    have hh' := strict_ancestor_val T hrs (Ne.symm hs0)
    have := congrArg Fin.val he
    change 0 = x.val at this
    change 0 < s.val at hh'
    omega
  have hsecond (u) (hu : u ∈ C) (hh : u.val < s.val) : u = T.root := by
    have hux := (hc _).mp hu
    have hus : Ancestor T u s := by
      rcases T.common_ancestors_comparable hux hsx with h|h
      · exact h
      · have := T.ancestor_le h
        omega
    have hun : u ≠ s := by intro he; have := congrArg Fin.val he; omega
    have h := T.ancestor_to_parent hus hun
    rw [((T.mem_children s T.root).mp hs).2] at h
    exact T.ancestor_antisymm h (T.root_ancestor _)
  have hca (u) (hu : u ∈ C) : u ∉ A := fun hv => ((ha _).mp hv).1 ((hc _).mp hu)
  have hcb (u) (hu : u ∈ C) : u ∉ B := fun hv => ((hb _).mp hv).1 ((hc _).mp hu)
  have hab (u) (hu : u ∈ A) : u ∉ B := by
    intro hv
    have he := T.lca_unique ((ha _).mp hu).2 ((hb _).mp hv).2
    exact hs0 he.symm
  refine ⟨s,C,A,B,hs0,hr,hm,?_,?_,hca,hcb,hab,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact rankIn_second C T.root s hr hm
      (strict_ancestor_val T hrs (Ne.symm hs0)) (fun u _ => Nat.zero_le _) hsecond
  · intro u
    by_cases hu : Ancestor T u x
    · exact Or.inl ((hc _).mpr hu)
    rcases hattach u hu with h|h
    · exact Or.inr (Or.inl ((ha _).mpr ⟨hu,h⟩))
    · exact Or.inr (Or.inr ((hb _).mpr ⟨hu,h⟩))
  · intro u hu v hv
    exact ancestor_iff_le_of_common ((hc _).mp hu) ((hc _).mp hv)
  · intro u hu
    exact ((hb _).mp hu).2.2.1
  · intro u hu
    exact hleaf _ ((ha _).mp hu).1
  · intro u hu
    exact hleaf _ ((hb _).mp hu).1
  · intro c hc' _ a ha'
    exact T.lca_shorten_left ((ha _).mp ha').2 (T.root_ancestor _) ((hc _).mp hc')
  · intro c hc' hn _ b hb'
    exact T.lca_shorten_left ((hb _).mp hb').2
      (T.child_below_on_spine hs hsx ((hc _).mp hc') hn) ((hc _).mp hc')
  · intro a ha' b hb'
    have h := T.lca_shorten_left ((ha _).mp ha').2 hrs hsx
    exact lca_extend_right (lca_symm h) (Ne.symm hs0) ((hb _).mp hb').2.2.1
  · apply Finset.card_le_one.mpr
    intro u hu v hv
    exact hunique ((ha _).mp hu).2 ((ha _).mp hv).2 hrnx
      (fun he => ((ha _).mp hu).1 (he ▸ hrx))
      (fun he => ((ha _).mp hv).1 (he ▸ hrx))
  · apply Finset.card_le_one.mpr
    intro u hu v hv
    exact hunique ((hb _).mp hu).2 ((hb _).mp hv).2 hsnx
      (fun he => ((hb _).mp hu).1 (he ▸ hsx))
      (fun he => ((hb _).mp hv).1 (he ▸ hsx))

end WeakTree3.RootedTree
