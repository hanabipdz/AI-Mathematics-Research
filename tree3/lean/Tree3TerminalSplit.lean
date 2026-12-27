import Tree3F122Structure

/-! Structure of S3,F(1,2,1)-free trees. Every nonroot branch
has exactly two leaf descendants, so each root limb is a chain
with an optional terminal cherry. -/
set_option maxHeartbeats 6000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

noncomputable def cone (T : RootedTree) (c : Fin T.n) : Finset (Fin T.n) :=
  Finset.univ.filter (fun u => Ancestor T c u)

theorem mem_cone (T : RootedTree) (c u : Fin T.n) :
    u ∈ T.cone c ↔ Ancestor T c u := by
  classical
  simp [cone]

theorem branch_not_leaf (T : RootedTree) {w : Fin T.n} (hb : T.Branch w) :
    ¬ T.Leaf w := by
  rintro hl
  obtain ⟨x,y,hx,hy,hxy⟩ := hb
  exact hx (hl x hxy.1).symm

theorem val_iff_of_comparable (T : RootedTree) {u v : Fin T.n}
    (h : Ancestor T u v ∨ Ancestor T v u) :
    Ancestor T u v ↔ u.val ≤ v.val := by
  constructor
  · exact T.ancestor_le
  · intro hv
    rcases h with h|h
    · exact h
    · have he : v = u := Fin.ext (Nat.le_antisymm (T.ancestor_le h) hv)
      rw [he]
      exact T.ancestor_refl _

theorem children_pair_eq (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) {w x y : Fin T.n}
    (hx : x ∈ T.children w) (hy : y ∈ T.children w) (hn : x ≠ y) :
    T.children w = {x,y} := by
  classical
  have hsub : ({x,y} : Finset _) ⊆ T.children w := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption
  have hc := T.children_card_le_two hs w
  have he : ({x,y} : Finset _) = T.children w :=
    Finset.eq_of_subset_of_card_le hsub (by simpa [hn] using hc)
  exact he.symm

theorem child_ancestor (T : RootedTree) {w x : Fin T.n}
    (hx : x ∈ T.children w) : Ancestor T w x ∧ w ≠ x := by
  obtain ⟨hn,hp⟩ := (T.mem_children _ _).mp hx
  refine ⟨?_,?_⟩
  · rw [← hp]; exact T.parent_ancestor x
  · intro he; exact T.child_parent_ne hn (hp.trans he)

theorem terminal_cone (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 1 2 1).tree T)
    {c : Fin T.n} (hc : c ≠ T.root) :
    ∃ P : Limb T, P.all = T.cone c ∧ P.L.card = P.R.card ∧ P.L.card ≤ 1 := by
  classical
  by_cases he : ∃ w, Ancestor T c w ∧ T.Branch w
  · obtain ⟨w,hcw,hw⟩ := he
    have hw0 : w ≠ T.root := by
      intro h
      rw [h] at hcw
      exact hc (T.ancestor_antisymm hcw (T.root_ancestor _))
    have comparable (u : Fin T.n) (hu : Ancestor T c u) :
        Ancestor T u w ∨ Ancestor T w u := by
      by_cases h : Ancestor T u w
      · exact Or.inl h
      by_cases h' : Ancestor T w u
      · exact Or.inr h'
      obtain ⟨z,hz⟩ := T.lca_exists u w
      obtain ⟨hzu,hzw⟩ := lca_proper_of_incomp hz ⟨h,h'⟩
      have hcz := hz.2.2 c hu hcw
      have hz0 : z ≠ T.root := by
        intro hh
        rw [hh] at hcz
        exact hc (T.ancestor_antisymm hcz (T.root_ancestor _))
      have hb : T.Branch z := ⟨u,w,hzu,hzw,hz⟩
      have hl := T.nonroot_branch_desc_leaf hf hb hz0 hz.2.1 hzw
      exact False.elim (T.branch_not_leaf hw hl)
    obtain ⟨x,y,hx,hy,hxy⟩ := T.branch_child_pair hw
    have hx' := T.child_ancestor hx
    have hy' := T.child_ancestor hy
    have hxleaf := T.nonroot_branch_desc_leaf hf hw hw0 hx'.1 hx'.2
    have hyleaf := T.nonroot_branch_desc_leaf hf hw hw0 hy'.1 hy'.2
    have hpar : T.parent x = T.parent y :=
      ((T.mem_children _ _).mp hx).2.trans ((T.mem_children _ _).mp hy).2.symm
    have hlca : IsLCA T w x y := by
      simpa only [((T.mem_children _ _).mp hx).2] using T.siblings_lca hpar hxy
    have cover' (u : Fin T.n) (hu : Ancestor T c u) :
        Ancestor T u w ∨ u = x ∨ u = y := by
      rcases comparable u hu with h|h
      · exact Or.inl h
      by_cases hh : w = u
      · exact Or.inl (by rw [← hh]; exact T.ancestor_refl _)
      obtain ⟨a,ha,hau⟩ := T.child_on_path h hh
      have ha' : a = x ∨ a = y := by
        rw [T.children_pair_eq hs hx hy hxy] at ha
        simpa using ha
      rcases ha' with rfl|rfl
      · exact Or.inr (Or.inl (hxleaf u hau))
      · exact Or.inr (Or.inr (hyleaf u hau))
    let H := (T.cone c).filter (fun u => Ancestor T u w)
    have hH (u : Fin T.n) : u ∈ H ↔ Ancestor T c u ∧ Ancestor T u w := by
      simp [H,T.mem_cone]
    let P : Limb T := {
      H := H, L := {x}, R := {y}
      chainH := by
        intro u hu v hv
        exact ancestor_iff_le_of_common ((hH u).mp hu).2 ((hH v).mp hv).2
      chainL := by
        intro u hu v hv
        have hu' : u = x := Finset.mem_singleton.mp hu
        have hv' : v = x := Finset.mem_singleton.mp hv
        subst u; subst v
        exact iff_of_true (T.ancestor_refl _) le_rfl
      chainR := by
        intro u hu v hv
        have hu' : u = y := Finset.mem_singleton.mp hu
        have hv' : v = y := Finset.mem_singleton.mp hv
        subst u; subst v
        exact iff_of_true (T.ancestor_refl _) le_rfl
      toL := by
        intro u hu v hv
        have he : v = x := Finset.mem_singleton.mp hv
        subst v
        exact ⟨T.ancestor_trans ((hH u).mp hu).2 hx'.1,
          fun he => hx'.2 (T.ancestor_antisymm hx'.1 (he ▸ ((hH u).mp hu).2))⟩
      toR := by
        intro u hu v hv
        have he : v = y := Finset.mem_singleton.mp hv
        subst v
        exact ⟨T.ancestor_trans ((hH u).mp hu).2 hy'.1,
          fun he => hy'.2 (T.ancestor_antisymm hy'.1 (he ▸ ((hH u).mp hu).2))⟩
      cross := by
        intro u hu v hv
        have hu' : u = x := Finset.mem_singleton.mp hu
        have hv' : v = y := Finset.mem_singleton.mp hv
        subst u; subst v
        exact proper_lca_incomp hlca hx'.2 hy'.2
      supportL := by intro _; exact ⟨w,(hH w).mpr ⟨hcw,T.ancestor_refl _⟩⟩
      supportR := by intro _; exact ⟨w,(hH w).mpr ⟨hcw,T.ancestor_refl _⟩⟩ }
    refine ⟨P,?_,by simp [P],by simp [P]⟩
    ext u
    simp only [Limb.all,P,Finset.mem_union,Finset.mem_singleton,T.mem_cone]
    constructor
    · rintro ((hu|hu)|hu)
      · exact ((hH u).mp hu).1
      · rw [hu]; exact T.ancestor_trans hcw hx'.1
      · rw [hu]; exact T.ancestor_trans hcw hy'.1
    · intro hu
      rcases cover' u hu with h|h|h
      · exact Or.inl (Or.inl ((hH u).mpr ⟨hu,h⟩))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  · have hchain (u : Fin T.n) (hu : u ∈ T.cone c)
        (v : Fin T.n) (hv : v ∈ T.cone c) : Ancestor T u v ∨ Ancestor T v u := by
      by_cases h : Ancestor T u v
      · exact Or.inl h
      by_cases h' : Ancestor T v u
      · exact Or.inr h'
      obtain ⟨z,hz⟩ := T.lca_exists u v
      obtain ⟨hzu,hzv⟩ := lca_proper_of_incomp hz ⟨h,h'⟩
      exact False.elim (he ⟨z,hz.2.2 c ((T.mem_cone _ _).mp hu)
        ((T.mem_cone _ _).mp hv),⟨u,v,hzu,hzv,hz⟩⟩)
    let P := Limb.ofChain (T.cone c) (fun u hu v hv =>
      T.val_iff_of_comparable (hchain u hu v hv))
    refine ⟨P,?_,by simp [P,Limb.ofChain],by simp [P,Limb.ofChain]⟩
    simp [P,Limb.all,Limb.ofChain]

theorem nonroot_of_cone (T : RootedTree) {c u : Fin T.n}
    (hc : c ≠ T.root) (hu : u ∈ T.cone c) : u ≠ T.root := by
  intro he
  have hh := (T.mem_cone _ _).mp hu
  rw [he] at hh
  exact hc (T.ancestor_antisymm hh (T.root_ancestor _))

theorem sibling_cones_incomp (T : RootedTree) {a b u v : Fin T.n}
    (ha : a ∈ T.children T.root) (hb : b ∈ T.children T.root)
    (hn : a ≠ b) (hu : u ∈ T.cone a) (hv : v ∈ T.cone b) :
    T.Incomp u v := by
  have hp : T.parent a = T.parent b :=
    ((T.mem_children _ _).mp ha).2.trans ((T.mem_children _ _).mp hb).2.symm
  have hl : IsLCA T T.root a b := by
    simpa only [((T.mem_children _ _).mp ha).2] using T.siblings_lca hp hn
  have hi := proper_lca_incomp hl (Ne.symm ((T.mem_children _ _).mp ha).1)
    (Ne.symm ((T.mem_children _ _).mp hb).1)
  exact incomp_symm (incomp_desc_right
    (incomp_symm (incomp_desc_right hi ((T.mem_cone _ _).mp hv)))
    ((T.mem_cone _ _).mp hu))

theorem terminal_root_split (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 1 2 1).tree T) :
    ∃ D : RootSplit T, D.A.L.card = D.A.R.card ∧ D.A.L.card ≤ 1 ∧
      D.B.L.card = D.B.R.card ∧ D.B.L.card ≤ 1 := by
  classical
  by_cases hr : T.Branch T.root
  · obtain ⟨a,b,ha,hb,hab⟩ := T.branch_child_pair hr
    have ha0 := ((T.mem_children _ _).mp ha).1
    have hb0 := ((T.mem_children _ _).mp hb).1
    obtain ⟨A,hA,hAl,hAl'⟩ := T.terminal_cone hs hf ha0
    obtain ⟨B,hB,hBl,hBl'⟩ := T.terminal_cone hs hf hb0
    have hc (u : Fin T.n) (hu : u ≠ T.root) :
        u ∈ T.cone a ∨ u ∈ T.cone b := by
      obtain ⟨c,hc,hcu⟩ := T.child_on_path (T.root_ancestor u) (Ne.symm hu)
      rw [T.children_pair_eq hs ha hb hab] at hc
      have hh : c = a ∨ c = b := by simpa using hc
      rcases hh with rfl|rfl
      · exact Or.inl ((T.mem_cone _ _).mpr hcu)
      · exact Or.inr ((T.mem_cone _ _).mpr hcu)
    let D : RootSplit T := {
      A := A, B := B
      cover := by
        intro u
        by_cases hu : u = T.root
        · exact Or.inl hu
        · rcases hc u hu with h|h
          · exact Or.inr (Or.inl (by rw [hA]; exact h))
          · exact Or.inr (Or.inr (by rw [hB]; exact h))
      nonrootA := by
        intro u hu
        rw [hA] at hu
        exact T.nonroot_of_cone ha0 hu
      nonrootB := by
        intro u hu
        rw [hB] at hu
        exact T.nonroot_of_cone hb0 hu
      cross := by
        intro u hu v hv
        rw [hA] at hu
        rw [hB] at hv
        exact T.sibling_cones_incomp ha hb hab hu hv }
    exact ⟨D,hAl,hAl',hBl,hBl'⟩
  · let Z : Limb T := Limb.ofChain ∅ (by simp)
    have hz : Z.all = ∅ := by simp [Z,Limb.all,Limb.ofChain]
    by_cases he : ∃ u : Fin T.n, u ≠ T.root
    · obtain ⟨v,hv⟩ := he
      obtain ⟨c,hc,hcv⟩ := T.child_on_path (T.root_ancestor v) (Ne.symm hv)
      have hc0 := ((T.mem_children _ _).mp hc).1
      have hc' (u : Fin T.n) (hu : u ≠ T.root) : u ∈ T.cone c := by
        obtain ⟨d,hd,hdu⟩ := T.child_on_path (T.root_ancestor u) (Ne.symm hu)
        have he : d = c := by
          by_contra hn
          have hp : T.parent d = T.parent c :=
            ((T.mem_children _ _).mp hd).2.trans ((T.mem_children _ _).mp hc).2.symm
          have hl : IsLCA T T.root d c := by
            simpa only [((T.mem_children _ _).mp hd).2] using T.siblings_lca hp hn
          exact hr ⟨d,c,Ne.symm ((T.mem_children _ _).mp hd).1,Ne.symm hc0,hl⟩
        rw [he] at hdu
        exact (T.mem_cone _ _).mpr hdu
      obtain ⟨A,hA,hAl,hAl'⟩ := T.terminal_cone hs hf hc0
      let D : RootSplit T := {
        A := A, B := Z
        cover := by
          intro u
          by_cases hu : u = T.root
          · exact Or.inl hu
          · exact Or.inr (Or.inl (by rw [hA]; exact hc' u hu))
        nonrootA := by
          intro u hu
          rw [hA] at hu
          exact T.nonroot_of_cone hc0 hu
        nonrootB := by intro u hu; rw [hz] at hu; exact False.elim (Finset.notMem_empty _ hu)
        cross := by intro u hu v hv; rw [hz] at hv; exact False.elim (Finset.notMem_empty _ hv) }
      exact ⟨D,hAl,hAl',by simp [D,Z,Limb.ofChain],by simp [D,Z,Limb.ofChain]⟩
    · have hu (u : Fin T.n) : u = T.root := by
        by_contra hn
        exact he ⟨u,hn⟩
      let D : RootSplit T := {
        A := Z, B := Z
        cover := by intro u; exact Or.inl (hu u)
        nonrootA := by intro u hh; rw [hz] at hh; exact False.elim (Finset.notMem_empty _ hh)
        nonrootB := by intro u hh; rw [hz] at hh; exact False.elim (Finset.notMem_empty _ hh)
        cross := by intro u hh; rw [hz] at hh; exact False.elim (Finset.notMem_empty _ hh) }
      exact ⟨D,by simp [D,Z,Limb.ofChain],by simp [D,Z,Limb.ofChain],
        by simp [D,Z,Limb.ofChain],by simp [D,Z,Limb.ofChain]⟩

end WeakTree3.RootedTree
