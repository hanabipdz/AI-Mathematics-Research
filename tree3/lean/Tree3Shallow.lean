import Tree3ThirdReduction

/-! Bounds for shallow binary trees. The arguments use parent codes
rather than identifying trees up to isomorphism. No compilation is
assumed by the statements in this file. -/
namespace WeakTree3
namespace RootedTree

theorem parent_ancestor (T : RootedTree) (v : Fin T.n) :
    Ancestor T (T.parent v) v :=
  T.ancestor_of_iterate _ _ 1 rfl

theorem ancestor_to_parent (T : RootedTree) {u v : Fin T.n}
    (h : Ancestor T u v) (hne : u ≠ v) : Ancestor T u (T.parent v) := by
  obtain ⟨k,_,hk⟩ := h
  cases k with
  | zero => exact False.elim (hne hk.symm)
  | succ k =>
    apply T.ancestor_of_iterate _ _ k
    simpa only [Function.iterate_succ_apply] using hk

theorem siblings_lca (T : RootedTree) {x y : Fin T.n}
    (hp : T.parent x = T.parent y) (hn : x ≠ y) :
    IsLCA T (T.parent x) x y := by
  refine ⟨T.parent_ancestor x,?_,?_⟩
  · rw [hp]
    exact T.parent_ancestor y
  · intro z hx hy
    by_cases he : z = x
    · subst z
      simpa only [← hp] using T.ancestor_to_parent hy hn
    · exact T.ancestor_to_parent hx he

noncomputable def children (T : RootedTree) (v : Fin T.n) : Finset (Fin T.n) :=
  Finset.univ.filter (fun u => u ≠ T.root ∧ T.parent u = v)

theorem mem_children (T : RootedTree) (u v : Fin T.n) :
    u ∈ T.children v ↔ u ≠ T.root ∧ T.parent u = v := by
  classical
  simp [children]

theorem child_parent_ne (T : RootedTree) {u : Fin T.n} (hu : u ≠ T.root) :
    T.parent u ≠ u := by
  have hz : u.val ≠ 0 := fun h => hu (Fin.ext h)
  have hd := T.decreases u hz
  intro he
  have hh := congrArg Fin.val he
  omega

theorem star_of_three_children (T : RootedTree) (p a b c : Fin T.n)
    (ha : a ∈ T.children p) (hb : b ∈ T.children p)
    (hc : c ∈ T.children p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Embeds Shape.star3.tree T := by
  obtain ⟨ha0,ha'⟩ := (T.mem_children a p).mp ha
  obtain ⟨hb0,hb'⟩ := (T.mem_children b p).mp hb
  obtain ⟨hc0,hc'⟩ := (T.mem_children c p).mp hc
  have habp : T.parent a = T.parent b := ha'.trans hb'.symm
  have hacp : T.parent a = T.parent c := ha'.trans hc'.symm
  have hbcp : T.parent b = T.parent c := hb'.trans hc'.symm
  have hpa : p ≠ a := ha' ▸ T.child_parent_ne ha0
  have hpb : p ≠ b := hb' ▸ T.child_parent_ne hb0
  have hpc : p ≠ c := hc' ▸ T.child_parent_ne hc0
  have h1 : IsLCA T p a b := by simpa only [ha'] using T.siblings_lca habp hab
  have h2 : IsLCA T p a c := by simpa only [ha'] using T.siblings_lca hacp hac
  have h3 : IsLCA T p b c := by simpa only [hb'] using T.siblings_lca hbcp hbc
  exact star_of_three_branches T p a b c hpa hpb hpc h1 h2 h3

theorem children_card_le_two (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T)
    (p : Fin T.n) : (T.children p).card ≤ 2 := by
  classical
  by_cases h : (T.children p).Nonempty
  · obtain ⟨a,ha⟩ := h
    have hh : ((T.children p).erase a).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro b hb c hc
      by_contra hbc
      obtain ⟨hba,hb'⟩ := Finset.mem_erase.mp hb
      obtain ⟨hca,hc'⟩ := Finset.mem_erase.mp hc
      exact hs (T.star_of_three_children p a b c ha hb' hc' hba.symm hca.symm hbc)
    have he := Finset.card_erase_of_mem ha
    omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he,Finset.card_empty]
    omega

-- Five vertices on one ancestor chain yield a path of four edges.
theorem path4_of_chain (T : RootedTree) (a b c d e : Fin T.n)
    (hab : Ancestor T a b) (hbc : Ancestor T b c)
    (hcd : Ancestor T c d) (hde : Ancestor T d e)
    (hab' : a.val < b.val) (hbc' : b.val < c.val)
    (hcd' : c.val < d.val) (hde' : d.val < e.val) :
    Embeds (Shape.path 4).tree T := by
  have hac := T.ancestor_trans hab hbc
  have had := T.ancestor_trans hac hcd
  have hae := T.ancestor_trans had hde
  have hbd := T.ancestor_trans hbc hcd
  have hbe := T.ancestor_trans hbd hde
  have hce := T.ancestor_trans hcd hde
  let f : Fin (Shape.path 4).size → Fin T.n := (fun i => (if i.val = 0 then a else (if i.val = 1 then b else (if i.val = 2 then c else (if i.val = 3 then d else e)))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp [f] at hh ⊢ <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.path 4) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp [f,T.ancestor_refl,hab,hbc,hcd,hde,hac,had,hae,hbd,hbe,hce]
  · intro w i j _ hn
    have h1 : ¬ i.val ≤ j.val :=
      fun h => hn.1 ((Shape.ancestor_iff (Shape.path 4) i j).mpr h)
    have h2 : ¬ j.val ≤ i.val :=
      fun h => hn.2 ((Shape.ancestor_iff (Shape.path 4) j i).mpr h)
    exact False.elim (by omega)

theorem parent_three_eq_root (T : RootedTree)
    (hp : ¬ Embeds (Shape.path 4).tree T) (v : Fin T.n) :
    T.parent (T.parent (T.parent v)) = T.root := by
  let d := T.parent v
  let c := T.parent d
  let b := T.parent c
  let a := T.parent b
  change b = T.root
  by_contra hn
  have hb : b.val ≠ 0 := fun h => hn (Fin.ext h)
  have hbc : b.val ≤ c.val := T.parent_le c
  have hcd : c.val ≤ d.val := T.parent_le d
  have hde : d.val ≤ v.val := T.parent_le v
  have hc : c.val ≠ 0 := by omega
  have hd : d.val ≠ 0 := by omega
  have hv : v.val ≠ 0 := by omega
  have hab' : a.val < b.val := T.decreases b hb
  have hbc' : b.val < c.val := T.decreases c hc
  have hcd' : c.val < d.val := T.decreases d hd
  have hde' : d.val < v.val := T.decreases v hv
  exact hp (T.path4_of_chain a b c d v (T.parent_ancestor b)
    (T.parent_ancestor c) (T.parent_ancestor d) (T.parent_ancestor v)
    hab' hbc' hcd' hde')

noncomputable def ball (T : RootedTree) : Nat → Finset (Fin T.n)
  | 0 => {T.root}
  | k+1 => insert T.root ((T.ball k).biUnion T.children)

theorem mem_ball_of_iterate (T : RootedTree) (k : Nat) (v : Fin T.n)
    (h : (T.parent^[k]) v = T.root) : v ∈ T.ball k := by
  classical
  induction k generalizing v with
  | zero =>
    have he : v = T.root := h
    simp [ball,he]
  | succ k ih =>
    by_cases hv : v = T.root
    · simp [ball,hv]
    · have hh : (T.parent^[k]) (T.parent v) = T.root := by
        simpa only [Function.iterate_succ_apply] using h
      have hm := ih (T.parent v) hh
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr
        ⟨T.parent v,hm,(T.mem_children v _).mpr ⟨hv,rfl⟩⟩

theorem children_union_bound (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T)
    (s : Finset (Fin T.n)) : (s.biUnion T.children).card ≤ 2*s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert,Finset.card_insert_of_notMem ha]
    have hu := Finset.card_union_le (T.children a) (s.biUnion T.children)
    have hc := T.children_card_le_two hs a
    omega

theorem ball_step (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T) (k : Nat) :
    (T.ball (k+1)).card ≤ 1+2*(T.ball k).card := by
  classical
  have hi := Finset.card_insert_le T.root ((T.ball k).biUnion T.children)
  have hu := T.children_union_bound hs (T.ball k)
  change (insert T.root ((T.ball k).biUnion T.children)).card ≤ _
  omega

theorem shallow_binary_size (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hp : ¬ Embeds (Shape.path 4).tree T) : T.n ≤ 15 := by
  classical
  have h0 : (T.ball 0).card ≤ 1 := by simp [ball]
  have h1 := T.ball_step hs 0
  have h2 := T.ball_step hs 1
  have h3 := T.ball_step hs 2
  have hb : (T.ball 3).card ≤ 15 := by
    change (T.ball 3).card ≤ 1+2*(T.ball 2).card at h3
    change (T.ball 2).card ≤ 1+2*(T.ball 1).card at h2
    change (T.ball 1).card ≤ 1+2*(T.ball 0).card at h1
    omega
  have hsub : (Finset.univ : Finset (Fin T.n)) ⊆ T.ball 3 := by
    intro v _
    apply T.mem_ball_of_iterate 3 v
    exact T.parent_three_eq_root hp v
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_univ,Fintype.card_fin] using le_trans hc hb

end RootedTree
end WeakTree3
