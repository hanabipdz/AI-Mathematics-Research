import Tree3ParentMaps

/-! Additional witnesses for the unresolved openings.
They do not assume a bound on the size of the target tree. -/
set_option maxHeartbeats 4000000
namespace WeakTree3.RootedTree

theorem F111_of_nonroot_branch (T : RootedTree) {w : Fin T.n}
    (hw : T.Branch w) (hn : w ≠ T.root) :
    Embeds (Shape.fork 1 1 1).tree T := by
  obtain ⟨a,b,hwa,hwb,hl⟩ := hw
  have hrw := T.root_ancestor w
  have hra := T.ancestor_trans hrw hl.1
  have hrb := T.ancestor_trans hrw hl.2.1
  have h0 := strict_ancestor_val T hrw (Ne.symm hn)
  have h1 := strict_ancestor_val T hl.1 hwa
  have h2 := strict_ancestor_val T hl.2.1 hwb
  have nab := incomp_ne (proper_lca_incomp hl hwa hwb)
  let f : Fin (Shape.fork 1 1 1).size → Fin T.n := (fun i => (if i.val = 0 then T.root else (if i.val = 1 then w else (if i.val = 2 then a else b))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f] <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.fork 1 1 1) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hrw,hra,hrb,hl.1,hl.2.1]
  · intro p i j hl' hi
    rcases Shape.fork_lca_cases p i j hl' with ⟨hz,hh⟩|⟨hz,hh⟩|⟨hz,hp,hq⟩
    · exact False.elim (hi.1 ((Shape.ancestor_iff _ _ _).mpr hh))
    · exact False.elim (hi.2 ((Shape.ancestor_iff _ _ _).mpr hh))
    · fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hp hq <;> simp_all [f,hl,lca_symm hl]

theorem F022_of_chains (T : RootedTree) {w a b c d : Fin T.n}
    (nwa : w ≠ a) (nwc : w ≠ c) (hl : IsLCA T w a c)
    (hab : Ancestor T a b) (nab : a ≠ b)
    (hcd : Ancestor T c d) (ncd : c ≠ d) :
    Embeds (Shape.fork 0 2 2).tree T := by
  have hwb := T.ancestor_trans hl.1 hab
  have hwd := T.ancestor_trans hl.2.1 hcd
  have hbc := lca_extend_left hl nwa hab
  have had := lca_extend_right hl nwc hcd
  have hbd := lca_extend_right hbc nwc hcd
  have h1 := strict_ancestor_val T hl.1 nwa
  have h2 := strict_ancestor_val T hab nab
  have h3 := strict_ancestor_val T hl.2.1 nwc
  have h4 := strict_ancestor_val T hcd ncd
  have nac := incomp_ne (proper_lca_incomp hl nwa nwc)
  have nbc := incomp_ne (proper_lca_incomp hbc
    (by intro he; have := congrArg Fin.val he; omega) nwc)
  have nad := incomp_ne (proper_lca_incomp had nwa
    (by intro he; have := congrArg Fin.val he; omega))
  have nbd := incomp_ne (proper_lca_incomp hbd
    (by intro he; have := congrArg Fin.val he; omega)
    (by intro he; have := congrArg Fin.val he; omega))
  let f : Fin (Shape.fork 0 2 2).size → Fin T.n := (fun i => (if i.val = 0 then w else (if i.val = 1 then a else (if i.val = 2 then b else (if i.val = 3 then c else d)))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f] <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.fork 0 2 2) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hl.1,hl.2.1,hab,hcd,hwb,hwd]
  · intro p i j hl' hi
    rcases Shape.fork_lca_cases p i j hl' with ⟨hz,hh⟩|⟨hz,hh⟩|⟨hz,hp,hq⟩
    · exact False.elim (hi.1 ((Shape.ancestor_iff _ _ _).mpr hh))
    · exact False.elim (hi.2 ((Shape.ancestor_iff _ _ _).mpr hh))
    · fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hp hq <;>
        simp_all [f,hl,hbc,had,hbd,lca_symm hl,lca_symm hbc,lca_symm had,lca_symm hbd]

-- In the F(1,1,1)-free case every branching vertex is the root.
theorem branch_is_root_of_noF111 (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 1 1 1).tree T) {w : Fin T.n}
    (hw : T.Branch w) : w = T.root := by
  by_contra hn
  exact hf (T.F111_of_nonroot_branch hw hn)

-- In an F(1,1,1)-free tree every nonroot vertex has at most
-- one child. Thus the subtrees below the root are chains.
theorem children_card_le_one_of_noF111 (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (w : Fin T.n) (hw : w ≠ T.root) : (T.children w).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hn
  obtain ⟨ha0,hpa⟩ := (T.mem_children _ _).mp ha
  obtain ⟨hb0,hpb⟩ := (T.mem_children _ _).mp hb
  have hwa : w ≠ a := by
    intro he
    exact T.child_parent_ne ha0 (hpa.trans he)
  have hwb : w ≠ b := by
    intro he
    exact T.child_parent_ne hb0 (hpb.trans he)
  have hl : IsLCA T w a b := by
    simpa only [hpa] using T.siblings_lca (hpa.trans hpb.symm) hn
  exact hw (T.branch_is_root_of_noF111 hf ⟨a,b,hwa,hwb,hl⟩)

-- Two descendants of the same nonroot vertex are comparable in
-- an F(1,1,1)-free tree. In particular each root branch is a chain.
theorem descendants_comparable_of_noF111 (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 1 1 1).tree T)
    {a u v : Fin T.n} (ha : a ≠ T.root)
    (hau : Ancestor T a u) (hav : Ancestor T a v) :
    Ancestor T u v ∨ Ancestor T v u := by
  classical
  by_cases huv : Ancestor T u v
  · exact Or.inl huv
  by_cases hvu : Ancestor T v u
  · exact Or.inr hvu
  obtain ⟨w,hw⟩ := T.lca_exists u v
  obtain ⟨hwu,hwv⟩ := lca_proper_of_incomp hw ⟨huv,hvu⟩
  have hwr := T.branch_is_root_of_noF111 hf ⟨u,v,hwu,hwv,hw⟩
  have haw := hw.2.2 a hau hav
  rw [hwr] at haw
  exact False.elim (ha (T.ancestor_antisymm haw (T.root_ancestor a)))

-- In the F(0,2,2)-free case at most one child of any vertex
-- has a strict descendant.
theorem internal_child_unique (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    {w a c b d : Fin T.n} (ha : a ∈ T.children w) (hc : c ∈ T.children w)
    (hab : Ancestor T a b) (nab : a ≠ b)
    (hcd : Ancestor T c d) (ncd : c ≠ d) : a = c := by
  obtain ⟨ha0,hpa⟩ := (T.mem_children _ _).mp ha
  obtain ⟨hc0,hpc⟩ := (T.mem_children _ _).mp hc
  by_contra hn
  have nwa : w ≠ a := by
    intro he
    exact T.child_parent_ne ha0 (hpa.trans he)
  have nwc : w ≠ c := by
    intro he
    exact T.child_parent_ne hc0 (hpc.trans he)
  have hl : IsLCA T w a c := by
    simpa only [hpa] using T.siblings_lca (hpa.trans hpc.symm) hn
  exact hf (T.F022_of_chains nwa nwc hl hab nab hcd ncd)

-- In an F(0,2,2)-free tree, all vertices with strict descendants
-- lie on a single chain.
theorem internal_vertices_comparable_of_noF022 (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    {a c : Fin T.n}
    (ha : ∃ b, Ancestor T a b ∧ a ≠ b)
    (hc : ∃ d, Ancestor T c d ∧ c ≠ d) :
    Ancestor T a c ∨ Ancestor T c a := by
  classical
  by_cases hac : Ancestor T a c
  · exact Or.inl hac
  by_cases hca : Ancestor T c a
  · exact Or.inr hca
  obtain ⟨w,hw⟩ := T.lca_exists a c
  obtain ⟨hwa,hwc⟩ := lca_proper_of_incomp hw ⟨hac,hca⟩
  obtain ⟨b,hab,nab⟩ := ha
  obtain ⟨d,hcd,ncd⟩ := hc
  exact False.elim (hf (T.F022_of_chains hwa hwc hw hab nab hcd ncd))

end WeakTree3.RootedTree
