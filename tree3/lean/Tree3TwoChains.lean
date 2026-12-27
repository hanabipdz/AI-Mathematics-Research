import Tree3Forbidden

/-! Classification of trees with at most two leaves, by their ancestor order.
No enumeration of the input tree's isomorphism type is used. -/
namespace WeakTree3
namespace RootedTree

-- Ancestor order is enough for an isomorphism of LCA structures.
theorem embeds_of_ancestor_equiv {S T : RootedTree} (e : Fin S.n ≃ Fin T.n)
    (he : ∀ x y, Ancestor S x y ↔ Ancestor T (e x) (e y)) : Embeds S T := by
  refine ⟨e,e.injective,?_⟩
  intro w x y hw
  refine ⟨(he _ _).mp hw.1,(he _ _).mp hw.2.1,?_⟩
  intro z hzx hzy
  obtain ⟨a,rfl⟩ := e.surjective z
  exact (he _ _).mp (hw.2.2 a ((he _ _).mpr hzx) ((he _ _).mpr hzy))

theorem mutual_of_ancestor_equiv {S T : RootedTree} (e : Fin S.n ≃ Fin T.n)
    (he : ∀ x y, Ancestor S x y ↔ Ancestor T (e x) (e y)) :
    Embeds S T ∧ Embeds T S := by
  refine ⟨embeds_of_ancestor_equiv e he,embeds_of_ancestor_equiv e.symm ?_⟩
  intro x y
  simpa using (he (e.symm x) (e.symm y)).symm

theorem ancestor_iff_le_of_common {T : RootedTree} {u v x : Fin T.n}
    (hu : Ancestor T u x) (hv : Ancestor T v x) :
    Ancestor T u v ↔ u.val ≤ v.val := by
  constructor
  · exact T.ancestor_le
  · intro h
    rcases T.common_ancestors_comparable hu hv with hh | hh
    · exact hh
    · have he : u = v := Fin.ext (Nat.le_antisymm h (T.ancestor_le hh))
      rw [he]; exact T.ancestor_refl _

-- The desired representation includes the two embeddings and the EXACT
-- size, so it can transfer both the badness and the budget.
def Represents (T : RootedTree) (p : ForkCode) : Prop :=
  p.genuine ∧ p.cost = T.n ∧ Embeds T p.shape.tree ∧ Embeds p.shape.tree T

theorem path_representation (T : RootedTree) (x : Fin T.n)
    (hx : ∀ u, Ancestor T u x) : Represents T ⟨0,T.n-1,0⟩ := by
  let p : ForkCode := ⟨0,T.n-1,0⟩
  have hg : p.genuine := by simp [p,ForkCode.genuine]
  have hc : p.cost = T.n := by have hn := T.nonempty; simp [p,ForkCode.cost]; omega
  have hn : T.n = p.shape.size := hc.symm.trans (ForkCode.shape_cost p hg).symm
  have hn' : T.n = p.shape.tree.n := hn
  let e : Fin T.n ≃ Fin p.shape.tree.n := (Fin.castOrderIso hn').toEquiv
  have he : ∀ u v, Ancestor T u v ↔ Ancestor p.shape.tree (e u) (e v) := by
    intro u v
    rw [ancestor_iff_le_of_common (hx u) (hx v),Shape.ancestor_iff]
    simp only [p,ForkCode.shape,Shape.rel]
    change u.val ≤ v.val ↔ (e u).val ≤ (e v).val
    simp [e]
  have h := mutual_of_ancestor_equiv e he
  exact ⟨hg,hc,h.1,h.2⟩

-- Rank inside a finite subset of the already topologically numbered tree.
noncomputable def rankIn {n : Nat} (C : Finset (Fin n)) (u : Fin n) (hu : u ∈ C) : Nat :=
  ((C.orderIsoOfFin rfl).symm ⟨u,hu⟩).val

theorem rankIn_lt {n : Nat} (C : Finset (Fin n)) (u : Fin n) (hu : u ∈ C) :
    rankIn C u hu < C.card := ((C.orderIsoOfFin rfl).symm ⟨u,hu⟩).isLt

theorem rankIn_le_iff {n : Nat} (C : Finset (Fin n)) (u v : Fin n) (hu : u ∈ C) (hv : v ∈ C) :
    rankIn C u hu ≤ rankIn C v hv ↔ u.val ≤ v.val := by
  change (C.orderIsoOfFin rfl).symm ⟨u,hu⟩ ≤ (C.orderIsoOfFin rfl).symm ⟨v,hv⟩ ↔ _
  rw [OrderIso.le_iff_le] <;> rfl

theorem rankIn_surj {n : Nat} (C : Finset (Fin n)) (i : Nat) (hi : i < C.card) :
    ∃ u : Fin n, ∃ hu : u ∈ C, rankIn C u hu = i := by
  let v := (C.orderIsoOfFin rfl) ⟨i,hi⟩
  refine ⟨v.val,v.property,?_⟩
  unfold rankIn
  change ((C.orderIsoOfFin rfl).symm ((C.orderIsoOfFin rfl) ⟨i,hi⟩)).val = i
  simp

-- An abstract three-block decomposition. C is the trunk (including
-- the fork vertex), L and R are the two strictly descending arms.
structure ForkPartition (T : RootedTree) where
  C : Finset (Fin T.n)
  L : Finset (Fin T.n)
  R : Finset (Fin T.n)
  Cpos : 0 < C.card
  Lpos : 0 < L.card
  Rpos : 0 < R.card
  sorted : R.card ≤ L.card
  cover : ∀ u, u ∈ C ∨ u ∈ L ∨ u ∈ R
  CL : ∀ u, u ∈ C → u ∉ L
  CR : ∀ u, u ∈ C → u ∉ R
  LR : ∀ u, u ∈ L → u ∉ R
  Cchain : ∀ u v, u ∈ C → v ∈ C → (Ancestor T u v ↔ u.val ≤ v.val)
  Lchain : ∀ u v, u ∈ L → v ∈ L → (Ancestor T u v ↔ u.val ≤ v.val)
  Rchain : ∀ u v, u ∈ R → v ∈ R → (Ancestor T u v ↔ u.val ≤ v.val)
  Cbelow : ∀ u v, u ∈ C → v ∈ L ∨ v ∈ R → Ancestor T u v
  notBelowC : ∀ u v, u ∈ L ∨ u ∈ R → v ∈ C → ¬ Ancestor T u v
  armsIncomp : ∀ u v, u ∈ L → v ∈ R → T.Incomp u v

namespace ForkPartition
variable {T : RootedTree}


def code (D : ForkPartition T) : ForkCode := ⟨D.C.card-1,D.L.card,D.R.card⟩

theorem code_genuine (D : ForkPartition T) : D.code.genuine := by
  refine ⟨D.sorted,?_⟩
  intro h; have hp := D.Rpos; change D.R.card = 0 at h; omega

theorem code_size (D : ForkPartition T) : D.code.shape.size = D.C.card+D.L.card+D.R.card := by
  have hp := D.Cpos; have hr := D.Rpos
  simp [code,ForkCode.shape,Shape.size,show D.R.card ≠ 0 by omega]
  omega

noncomputable def number (D : ForkPartition T) (u : Fin T.n) : Nat := by
  classical
  exact if hc : u ∈ D.C then rankIn D.C u hc
    else if hl : u ∈ D.L then D.C.card + rankIn D.L u hl
    else D.C.card + D.L.card + rankIn D.R u (by
      rcases D.cover u with h|h|h
      · exact False.elim (hc h)
      · exact False.elim (hl h)
      · exact h)

theorem number_C (D : ForkPartition T) {u : Fin T.n} (h : u ∈ D.C) :
    D.number u = rankIn D.C u h := by
  classical
  simp [number,h]

theorem number_L (D : ForkPartition T) {u : Fin T.n} (h : u ∈ D.L) :
    D.number u = D.C.card + rankIn D.L u h := by
  classical
  have hc : u ∉ D.C := fun hc => D.CL u hc h
  simp [number,h,hc]

theorem number_R (D : ForkPartition T) {u : Fin T.n} (h : u ∈ D.R) :
    D.number u = D.C.card+D.L.card + rankIn D.R u h := by
  classical
  have hc : u ∉ D.C := fun hc => D.CR u hc h
  have hl : u ∉ D.L := fun hl => D.LR u hl h
  simp [number,h,hc,hl]

theorem number_lt (D : ForkPartition T) (u : Fin T.n) : D.number u < D.code.shape.size := by
  rw [D.code_size]
  rcases D.cover u with h|h|h
  · rw [D.number_C h]; have := rankIn_lt D.C u h; omega
  · rw [D.number_L h]; have := rankIn_lt D.L u h; omega
  · rw [D.number_R h]; have := rankIn_lt D.R u h; omega

-- The arithmetic ancestor relation on the canonical fork is exactly the
-- three-block order (trunk before both arms, no comparisons across arms).
theorem rel_number (D : ForkPartition T) (u v : Fin T.n) :
    Ancestor T u v ↔ D.code.shape.rel (D.number u) (D.number v) := by
  have hc := D.Cpos; have hr := D.Rpos
  have hs : D.code.shape = Shape.fork (D.C.card-1) D.L.card D.R.card := by
    simp [code,ForkCode.shape,show D.R.card ≠ 0 by omega]
  rw [hs]
  simp only [Shape.rel]
  rcases D.cover u with hu|hu|hu <;> rcases D.cover v with hv|hv|hv
  · rw [D.Cchain u v hu hv, D.number_C hu,D.number_C hv,← rankIn_le_iff D.C u v hu hv]
    have h₁ := rankIn_lt D.C u hu; have h₂ := rankIn_lt D.C v hv; omega
  · rw [D.number_C hu,D.number_L hv]
    have hh := D.Cbelow u v hu (Or.inl hv)
    have h₁ := rankIn_lt D.C u hu; have h₂ := rankIn_lt D.L v hv
    simp only [hh,true_iff]; omega
  · rw [D.number_C hu,D.number_R hv]
    have hh := D.Cbelow u v hu (Or.inr hv)
    have h₁ := rankIn_lt D.C u hu; have h₂ := rankIn_lt D.R v hv
    simp only [hh,true_iff]; omega
  · rw [D.number_L hu,D.number_C hv]
    have hh := D.notBelowC u v (Or.inl hu) hv
    have h₁ := rankIn_lt D.L u hu; have h₂ := rankIn_lt D.C v hv
    simp only [hh,false_iff]; omega
  · rw [D.Lchain u v hu hv,D.number_L hu,D.number_L hv,← rankIn_le_iff D.L u v hu hv]
    have h₁ := rankIn_lt D.L u hu; have h₂ := rankIn_lt D.L v hv; omega
  · rw [D.number_L hu,D.number_R hv]
    have hh := (D.armsIncomp u v hu hv).1
    have h₁ := rankIn_lt D.L u hu; have h₂ := rankIn_lt D.R v hv
    simp only [hh,false_iff]; omega
  · rw [D.number_R hu,D.number_C hv]
    have hh := D.notBelowC u v (Or.inr hu) hv
    have h₁ := rankIn_lt D.R u hu; have h₂ := rankIn_lt D.C v hv
    simp only [hh,false_iff]; omega
  · rw [D.number_R hu,D.number_L hv]
    have hh := (D.armsIncomp v u hv hu).2
    have h₁ := rankIn_lt D.R u hu; have h₂ := rankIn_lt D.L v hv
    simp only [hh,false_iff]; omega
  · rw [D.Rchain u v hu hv,D.number_R hu,D.number_R hv,← rankIn_le_iff D.R u v hu hv]
    have h₁ := rankIn_lt D.R u hu; have h₂ := rankIn_lt D.R v hv; omega

noncomputable def toFin (D : ForkPartition T) (u : Fin T.n) : Fin D.code.shape.size :=
  ⟨D.number u,D.number_lt u⟩

theorem toFin_injective (D : ForkPartition T) : Function.Injective D.toFin := by
  intro u v he
  have hn : D.number u = D.number v := congrArg Fin.val he
  apply T.ancestor_antisymm
  · apply (D.rel_number u v).mpr; rw [hn]; exact D.code.shape.rel_refl _
  · apply (D.rel_number v u).mpr; rw [hn]; exact D.code.shape.rel_refl _

theorem toFin_surjective (D : ForkPartition T) : Function.Surjective D.toFin := by
  intro i
  have hi := i.isLt
  have hs := D.code_size
  by_cases hc : i.val < D.C.card
  · obtain ⟨u,hu,he⟩ := rankIn_surj D.C i.val hc
    exact ⟨u,Fin.ext ((D.number_C hu).trans he)⟩
  by_cases hl : i.val < D.C.card+D.L.card
  · obtain ⟨u,hu,he⟩ := rankIn_surj D.L (i.val-D.C.card) (by omega)
    refine ⟨u,Fin.ext ?_⟩
    change D.number u = i.val
    rw [D.number_L hu,he]; omega
  · obtain ⟨u,hu,he⟩ := rankIn_surj D.R (i.val-(D.C.card+D.L.card)) (by omega)
    refine ⟨u,Fin.ext ?_⟩
    change D.number u = i.val
    rw [D.number_R hu,he]; omega

theorem represents (D : ForkPartition T) : Represents T D.code := by
  classical
  let e : Fin T.n ≃ Fin D.code.shape.tree.n := Equiv.ofBijective D.toFin ⟨D.toFin_injective,D.toFin_surjective⟩
  have he : ∀ u v, Ancestor T u v ↔ Ancestor D.code.shape.tree (e u) (e v) := by
    intro u v
    rw [Shape.ancestor_iff]
    exact D.rel_number u v
  have h := mutual_of_ancestor_equiv e he
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin] at hcard
  exact ⟨D.code_genuine,(ForkCode.shape_cost D.code D.code_genuine).symm.trans hcard.symm,h.1,h.2⟩

end ForkPartition

-- Construct the partition from two leaf chains. Their intersection is
-- exactly the chain of ancestors of w = lca(x,y).
noncomputable def trunk (T : RootedTree) (w : Fin T.n) : Finset (Fin T.n) := by
  classical
  exact Finset.univ.filter (fun u => Ancestor T u w)
noncomputable def arm (T : RootedTree) (w x : Fin T.n) : Finset (Fin T.n) := by
  classical
  exact Finset.univ.filter (fun u => Ancestor T u x ∧ ¬ Ancestor T u w)

theorem mem_trunk (T : RootedTree) (w u : Fin T.n) : u ∈ T.trunk w ↔ Ancestor T u w := by
  classical
  simp [trunk]
theorem mem_arm (T : RootedTree) (w x u : Fin T.n) : u ∈ T.arm w x ↔ Ancestor T u x ∧ ¬ Ancestor T u w := by
  classical
  simp [arm]

theorem two_leaf_partition (T : RootedTree) (x y w : Fin T.n)
    (hx : T.Leaf x) (hy : T.Leaf y) (hxy : x ≠ y) (hw : IsLCA T w x y)
    (hcover : ∀ u, Ancestor T u x ∨ Ancestor T u y)
    (hsort : (T.arm w y).card ≤ (T.arm w x).card) : Nonempty (ForkPartition T) := by
  classical
  have hp := lca_proper_of_incomp hw (distinct_leaves_incomp hx hy hxy)
  refine ⟨{ C := T.trunk w, L := T.arm w x, R := T.arm w y, Cpos := ?_, Lpos := ?_, Rpos := ?_, sorted := hsort, cover := ?_, CL := ?_, CR := ?_, LR := ?_, Cchain := ?_, Lchain := ?_, Rchain := ?_, Cbelow := ?_, notBelowC := ?_, armsIncomp := ?_ }⟩
  · exact Finset.card_pos.mpr ⟨w,(T.mem_trunk w w).mpr (T.ancestor_refl w)⟩
  · apply Finset.card_pos.mpr; refine ⟨x,(T.mem_arm w x x).mpr ⟨T.ancestor_refl x,?_⟩⟩
    intro h; exact hp.1 (T.ancestor_antisymm hw.1 h)
  · apply Finset.card_pos.mpr; refine ⟨y,(T.mem_arm w y y).mpr ⟨T.ancestor_refl y,?_⟩⟩
    intro h; exact hp.2 (T.ancestor_antisymm hw.2.1 h)
  · intro u
    by_cases h : Ancestor T u w
    · exact Or.inl ((T.mem_trunk w u).mpr h)
    · rcases hcover u with hux|huy
      · exact Or.inr (Or.inl ((T.mem_arm w x u).mpr ⟨hux,h⟩))
      · exact Or.inr (Or.inr ((T.mem_arm w y u).mpr ⟨huy,h⟩))
  · intro u hc hl; exact ((T.mem_arm w x u).mp hl).2 ((T.mem_trunk w u).mp hc)
  · intro u hc hr; exact ((T.mem_arm w y u).mp hr).2 ((T.mem_trunk w u).mp hc)
  · intro u hl hr
    have h := (T.mem_arm w x u).mp hl; have h' := (T.mem_arm w y u).mp hr
    exact h.2 (hw.2.2 u h.1 h'.1)
  · intro u v hu hv
    exact ancestor_iff_le_of_common ((T.mem_trunk w u).mp hu) ((T.mem_trunk w v).mp hv)
  · intro u v hu hv
    exact ancestor_iff_le_of_common ((T.mem_arm w x u).mp hu).1 ((T.mem_arm w x v).mp hv).1
  · intro u v hu hv
    exact ancestor_iff_le_of_common ((T.mem_arm w y u).mp hu).1 ((T.mem_arm w y v).mp hv).1
  · intro u v hu hv
    have huw := (T.mem_trunk w u).mp hu
    rcases hv with hv|hv
    · have h := (T.mem_arm w x v).mp hv
      rcases T.common_ancestors_comparable hw.1 h.1 with h'|h'
      · exact T.ancestor_trans huw h'
      · exact False.elim (h.2 h')
    · have h := (T.mem_arm w y v).mp hv
      rcases T.common_ancestors_comparable hw.2.1 h.1 with h'|h'
      · exact T.ancestor_trans huw h'
      · exact False.elim (h.2 h')
  · intro u v hu hv huv
    have huw := T.ancestor_trans huv ((T.mem_trunk w v).mp hv)
    rcases hu with hu|hu
    · exact ((T.mem_arm w x u).mp hu).2 huw
    · exact ((T.mem_arm w y u).mp hu).2 huw
  · intro u v hu hv
    have h := (T.mem_arm w x u).mp hu; have h' := (T.mem_arm w y v).mp hv
    exact ⟨fun huv => h.2 (hw.2.2 u h.1 (T.ancestor_trans huv h'.1)),
      fun hvu => h'.2 (hw.2.2 v (T.ancestor_trans hvu h.1) h'.1)⟩

theorem forbidden_star_q_representation (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hq : ¬ Embeds Shape.q.tree T) :
    ∃ p : ForkCode, Represents T p := by
  rcases T.one_or_two_leaf_cover hs hq with ⟨x,hx,hcover⟩ | ⟨x,y,hx,hy,hxy,hcover⟩
  · exact ⟨_,path_representation T x hcover⟩
  · obtain ⟨w,hw⟩ := T.lca_exists x y
    by_cases hsort : (T.arm w y).card ≤ (T.arm w x).card
    · obtain ⟨D⟩ := two_leaf_partition T x y w hx hy hxy hw hcover hsort
      exact ⟨D.code,D.represents⟩
    · obtain ⟨D⟩ := two_leaf_partition T y x w hy hx (Ne.symm hxy) (lca_symm hw)
        (fun u => Or.comm.mp (hcover u)) (by omega)
      exact ⟨D.code,D.represents⟩

-- The third forbidden prefix forces h ≤ 2. For paths, h = 0 by
-- genuineness. For forks with h ≥ 3, coordinate embedding gives a contradiction.
theorem rowII1_representation (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hq : ¬ Embeds Shape.q.tree T)
    (hf : ¬ Embeds (Shape.fork 3 1 1).tree T) :
    ∃ p : ForkCode, Represents T p ∧ p.h ≤ 2 := by
  obtain ⟨p,hp⟩ := forbidden_star_q_representation T hs hq
  refine ⟨p,hp,?_⟩
  by_cases hb : p.b = 0
  · have hh := hp.1.2 hb; omega
  · by_contra hn
    have hh : 3 ≤ p.h := by omega
    have hba := hp.1.1
    have he : Embeds (Shape.fork 3 1 1).tree p.shape.tree := by
      simpa [ForkCode.shape,hb] using (Shape.fork_embedding_sufficient hh (by omega : 1 ≤ p.a) (by omega : 1 ≤ p.b))
    exact hf (embeds_trans he hp.2.2.2)

end RootedTree
end WeakTree3
