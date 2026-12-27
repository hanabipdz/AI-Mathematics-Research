import Tree3MixedSize

/-! Trees avoiding F(0,2,1) have a chain ending in a set of leaves. -/
namespace WeakTree3
namespace RootedTree

theorem F021_of_chain (T : RootedTree) {w a b : Fin T.n}
    (hw : T.Branch w) (hwa : Ancestor T w a) (nwa : w ≠ a)
    (hab : Ancestor T a b) (nab : a ≠ b) :
    Embeds (Shape.fork 0 2 1).tree T := by
  obtain ⟨z,nwz,haz⟩ := T.branch_opposite hw hwa
  have hbz := lca_extend_left haz nwa hab
  have hwb := T.ancestor_trans hwa hab
  have h1 := strict_ancestor_val T hwa nwa
  have h2 := strict_ancestor_val T hab nab
  have naz := incomp_ne (proper_lca_incomp haz nwa nwz)
  have nbz := incomp_ne (proper_lca_incomp hbz
    (by intro he; have := congrArg Fin.val he; omega) nwz)
  let f : Fin (Shape.fork 0 2 1).size → Fin T.n := (fun i => (if i.val = 0 then w else (if i.val = 1 then a else (if i.val = 2 then b else z))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f,ne_comm] <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.fork 0 2 1) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hwa,hab,hwb,haz.2.1]
  · intro p i j hl hn
    rcases Shape.fork_lca_cases p i j hl with ⟨hz,hh⟩|⟨hz,hh⟩|⟨hz,hi,hj⟩
    · exact False.elim (hn.1 ((Shape.ancestor_iff _ _ _).mpr hh))
    · exact False.elim (hn.2 ((Shape.ancestor_iff _ _ _).mpr hh))
    · fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hi hj <;>
        simp_all [f,haz,hbz,lca_symm haz,lca_symm hbz]

def BroomAt (T : RootedTree) (w : Fin T.n) : Prop :=
  ∀ u, Ancestor T u w ∨ (Ancestor T w u ∧ T.Leaf u)

theorem broomAt_of_noF021 (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 1).tree T) :
    ∃ w, T.BroomAt w := by
  classical
  rcases T.chainTree_or_branch with hc|⟨w,hw⟩
  · obtain ⟨w,hw,_⟩ := T.leaf_above T.root
    refine ⟨w,?_⟩
    intro u
    rcases hc u w with h|h
    · exact Or.inl h
    · rw [hw u h]
      exact Or.inl (T.ancestor_refl _)
  · refine ⟨w,?_⟩
    intro u
    by_cases hu : Ancestor T u w
    · exact Or.inl hu
    by_cases hw' : Ancestor T w u
    · right
      refine ⟨hw',?_⟩
      intro v hv
      by_contra hn
      have nwu : w ≠ u := by
        intro he
        apply hu
        rw [he]
        exact T.ancestor_refl _
      exact hf (T.F021_of_chain hw hw' nwu hv (Ne.symm hn))
    · obtain ⟨z,hz⟩ := T.lca_exists w u
      have hinc : T.Incomp w u := ⟨hw',hu⟩
      obtain ⟨hzw,hzu⟩ := lca_proper_of_incomp hz hinc
      obtain ⟨a,b,hwa,hwb,hab⟩ := hw
      have hn : w ≠ a := hwa
      exact False.elim (hf (T.F021_of_chain ⟨w,u,hzw,hzu,hz⟩
        hz.1 hzw hab.1 hn))

-- A finite chain ending at tip, with all other vertices leaves.
structure BroomPartition (T : RootedTree) where
  tip : Fin T.n
  C : Finset (Fin T.n)
  L : Finset (Fin T.n)
  tip_mem : tip ∈ C
  cover : ∀ u, u ∈ C ∨ u ∈ L
  disj : ∀ u, u ∈ C → u ∉ L
  top : ∀ u ∈ C, u.val ≤ tip.val
  chain : ∀ u ∈ C, ∀ v ∈ C, (Ancestor T u v ↔ u.val ≤ v.val)
  below : ∀ u ∈ C, ∀ v ∈ L, Ancestor T u v
  leaf : ∀ u ∈ L, T.Leaf u
  lca : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → IsLCA T tip u v

noncomputable def broomPartition (T : RootedTree) (w : Fin T.n)
    (hw : T.BroomAt w) : BroomPartition T := by
  classical
  let C := Finset.univ.filter (fun u => Ancestor T u w)
  let L := Finset.univ \ C
  have hc (u) : u ∈ C ↔ Ancestor T u w := by simp [C]
  have hl (u) : u ∈ L ↔ ¬ Ancestor T u w := by simp [L,hc]
  have hd (u) (hu : u ∈ L) : Ancestor T w u ∧ T.Leaf u :=
    (hw u).resolve_left ((hl u).mp hu)
  refine ⟨w,C,L,(hc _).mpr (T.ancestor_refl _),?_,?_,?_,?_,?_,?_,?_⟩
  · intro u
    by_cases hu : Ancestor T u w
    · exact Or.inl ((hc _).mpr hu)
    · exact Or.inr ((hl _).mpr hu)
  · intro u hu hv
    exact (hl _).mp hv ((hc _).mp hu)
  · intro u hu
    exact T.ancestor_le ((hc _).mp hu)
  · intro u hu v hv
    exact ancestor_iff_le_of_common ((hc _).mp hu) ((hc _).mp hv)
  · intro u hu v hv
    exact T.ancestor_trans ((hc _).mp hu) (hd v hv).1
  · intro u hu
    exact (hd u hu).2
  · intro u hu v hv huv
    refine ⟨(hd u hu).1,(hd v hv).1,?_⟩
    intro z hzu hzv
    by_cases hzw : Ancestor T z w
    · exact hzw
    · have hzl : z ∈ L := (hl _).mpr hzw
      have hzu' := (hd z hzl).2 u hzu
      have hzv' := (hd z hzl).2 v hzv
      exact False.elim (huv (hzu'.trans hzv'.symm))

-- Map a finite ordered set into the last positions of another one.
noncomputable def blockMap {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card ≤ D.card) (u : ↥C) : ↥D :=
  (D.orderIsoOfFin rfl) ⟨D.card-C.card+rankIn C u.val u.property,by
    have hh := rankIn_lt C u.val u.property
    omega⟩

theorem blockMap_le_iff {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card ≤ D.card) (u v : ↥C) :
    blockMap C D h u ≤ blockMap C D h v ↔ u ≤ v := by
  unfold blockMap
  rw [OrderIso.le_iff_le]
  change D.card-C.card+rankIn C u.val u.property ≤ D.card-C.card+rankIn C v.val v.property ↔
    u.val.val ≤ v.val.val
  have hh := rankIn_le_iff C u.val v.val u.property v.property
  omega

theorem blockMap_injective {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card ≤ D.card) : Function.Injective (blockMap C D h) := by
  intro u v he
  exact le_antisymm ((blockMap_le_iff C D h u v).mp (le_of_eq he))
    ((blockMap_le_iff C D h v u).mp (le_of_eq he.symm))

theorem rankIn_top {n : Nat} (C : Finset (Fin n)) (u : Fin n) (hu : u ∈ C)
    (ht : ∀ v ∈ C, v.val ≤ u.val) : rankIn C u hu = C.card-1 := by
  have hh := rankIn_lt C u hu
  by_contra hn
  obtain ⟨v,hv,he⟩ := rankIn_surj C (rankIn C u hu+1) (by omega)
  have hl := (rankIn_le_iff C v u hv hu).mpr (ht v hv)
  omega

theorem blockMap_top {n m : Nat} (C : Finset (Fin n)) (D : Finset (Fin m))
    (h : C.card ≤ D.card) (u : Fin n) (v : Fin m) (hu : u ∈ C) (hv : v ∈ D)
    (ht : ∀ x ∈ C, x.val ≤ u.val) (ht' : ∀ x ∈ D, x.val ≤ v.val) :
    (blockMap C D h ⟨u,hu⟩).val = v := by
  have hcu := rankIn_top C u hu ht
  have hdv := rankIn_top D v hv ht'
  let z := blockMap C D h ⟨u,hu⟩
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
  have hp := Finset.card_pos.mpr (show C.Nonempty from ⟨u,hu⟩)
  have hh : rankIn D v hv ≤ rankIn D z.val z.property := by omega
  have hh' := (rankIn_le_iff D v z.val hv z.property).mp hh
  apply Fin.ext
  exact Nat.le_antisymm (ht' z.val z.property) hh'

namespace BroomPartition

theorem embeds_of_counts {S T : RootedTree} (P : BroomPartition S) (Q : BroomPartition T)
    (hc : P.C.card ≤ Q.C.card) (hl : P.L.card ≤ Q.L.card) : Embeds S T := by
  classical
  let f : Fin S.n → Fin T.n := fun u =>
    if h : u ∈ P.C then (blockMap P.C Q.C hc ⟨u,h⟩).val
    else (blockMap P.L Q.L hl ⟨u,(P.cover u).resolve_left h⟩).val
  have fc (u : Fin S.n) (hu : u ∈ P.C) :
      f u = (blockMap P.C Q.C hc ⟨u,hu⟩).val := by simp [f,hu]
  have fl (u : Fin S.n) (hu : u ∈ P.L) :
      f u = (blockMap P.L Q.L hl ⟨u,hu⟩).val := by
    have hn : u ∉ P.C := fun h => P.disj u h hu
    simp [f,hn]
  have fmC (u : Fin S.n) (hu : u ∈ P.C) : f u ∈ Q.C := by
    rw [fc u hu]; exact (blockMap P.C Q.C hc ⟨u,hu⟩).property
  have fmL (u : Fin S.n) (hu : u ∈ P.L) : f u ∈ Q.L := by
    rw [fl u hu]; exact (blockMap P.L Q.L hl ⟨u,hu⟩).property
  have ft : f P.tip = Q.tip := by
    rw [fc _ P.tip_mem]
    exact blockMap_top P.C Q.C hc P.tip Q.tip P.tip_mem Q.tip_mem P.top Q.top
  have fi : Function.Injective f := by
    intro u v he
    rcases P.cover u with hu|hu <;> rcases P.cover v with hv|hv
    · rw [fc u hu,fc v hv] at he
      exact congrArg Subtype.val
        (blockMap_injective P.C Q.C hc (Subtype.ext he))
    · exact False.elim (Q.disj _ (fmC u hu) (he.symm ▸ fmL v hv))
    · exact False.elim (Q.disj _ (fmC v hv) (he ▸ fmL u hu))
    · rw [fl u hu,fl v hv] at he
      exact congrArg Subtype.val
        (blockMap_injective P.L Q.L hl (Subtype.ext he))
  have fa : ∀ u v, Ancestor S u v → Ancestor T (f u) (f v) := by
    intro u v huv
    rcases P.cover u with hu|hu <;> rcases P.cover v with hv|hv
    · apply (Q.chain _ (fmC u hu) _ (fmC v hv)).mpr
      have hle := (P.chain u hu v hv).mp huv
      have hh : (⟨u,hu⟩ : ↥P.C) ≤ ⟨v,hv⟩ := hle
      have hh' := (blockMap_le_iff P.C Q.C hc ⟨u,hu⟩ ⟨v,hv⟩).mpr hh
      rw [fc u hu,fc v hv]
      exact hh'
    · exact Q.below _ (fmC u hu) _ (fmL v hv)
    · have he : v = u := P.leaf u hu v huv
      subst v
      exact T.ancestor_refl _
    · have he : v = u := P.leaf u hu v huv
      subst v
      exact T.ancestor_refl _
  apply embeds_of_order_and_incomp f fi fa
  intro w u v hw hi
  have hu : u ∈ P.L := by
    rcases P.cover u with h|h
    · rcases P.cover v with h'|h'
      · have hh : u.val ≤ v.val ∨ v.val ≤ u.val := le_total _ _
        rcases hh with hh|hh
        · exact False.elim (hi.1 ((P.chain u h v h').mpr hh))
        · exact False.elim (hi.2 ((P.chain v h' u h).mpr hh))
      · exact False.elim (hi.1 (P.below u h v h'))
    · exact h
  have hv : v ∈ P.L := by
    rcases P.cover v with h|h
    · exact False.elim (hi.2 (P.below v h u hu))
    · exact h
  have hn : u ≠ v := incomp_ne hi
  have he : w = P.tip := S.lca_unique hw (P.lca u hu v hv hn)
  rw [he,ft]
  exact Q.lca _ (fmL u hu) _ (fmL v hv) (fun h => hn (fi h))

theorem size_eq {T : RootedTree} (P : BroomPartition T) : P.C.card+P.L.card = T.n := by
  classical
  have hd : Disjoint P.C P.L := Finset.disjoint_left.mpr (by
    intro u hu hv
    exact P.disj u hu hv)
  have he : P.C ∪ P.L = Finset.univ := by
    ext u
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    exact P.cover u
  rw [← Finset.card_union_of_disjoint hd,he,Finset.card_univ,Fintype.card_fin]

end BroomPartition

noncomputable def broomPartitionOfNoF021 (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 1).tree T) : BroomPartition T :=
  T.broomPartition _ (Classical.choose_spec (T.broomAt_of_noF021 hf))

end RootedTree

end WeakTree3
