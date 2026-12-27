import Tree3ShallowBound

/-! The S3,F(2,1,1),P6 opening: no branching below depth one,
and height at most four. -/
namespace WeakTree3
namespace RootedTree

theorem path5_of_chain (T : RootedTree) (a b c d e g : Fin T.n)
    (hab : Ancestor T a b) (hbc : Ancestor T b c)
    (hcd : Ancestor T c d) (hde : Ancestor T d e) (heg : Ancestor T e g)
    (hab' : a.val < b.val) (hbc' : b.val < c.val)
    (hcd' : c.val < d.val) (hde' : d.val < e.val) (heg' : e.val < g.val) :
    Embeds (Shape.path 5).tree T := by
  have hac := T.ancestor_trans hab hbc
  have had := T.ancestor_trans hac hcd
  have hae := T.ancestor_trans had hde
  have hag := T.ancestor_trans hae heg
  have hbd := T.ancestor_trans hbc hcd
  have hbe := T.ancestor_trans hbd hde
  have hbg := T.ancestor_trans hbe heg
  have hce := T.ancestor_trans hcd hde
  have hcg := T.ancestor_trans hce heg
  have hdg := T.ancestor_trans hde heg
  let f : Fin (Shape.path 5).size → Fin T.n := (fun i => (if i.val = 0 then a else (if i.val = 1 then b else (if i.val = 2 then c else (if i.val = 3 then d else (if i.val = 4 then e else g))))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp [f] at hh ⊢ <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.path 5) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp [f,T.ancestor_refl,hab,hbc,hcd,hde,heg,hac,had,hae,hag,hbd,hbe,hbg,hce,hcg,hdg]
  · intro w i j _ hn
    have h1 : ¬ i.val ≤ j.val :=
      fun h => hn.1 ((Shape.ancestor_iff (Shape.path 5) i j).mpr h)
    have h2 : ¬ j.val ≤ i.val :=
      fun h => hn.2 ((Shape.ancestor_iff (Shape.path 5) j i).mpr h)
    exact False.elim (by omega)

theorem parent_four_eq_root (T : RootedTree)
    (hp : ¬ Embeds (Shape.path 5).tree T) (v : Fin T.n) :
    T.parent (T.parent (T.parent (T.parent v))) = T.root := by
  let e := T.parent v
  let d := T.parent e
  let c := T.parent d
  let b := T.parent c
  let a := T.parent b
  change b = T.root
  by_contra hn
  have hb : b.val ≠ 0 := fun h => hn (Fin.ext h)
  have hbc : b.val ≤ c.val := T.parent_le c
  have hcd : c.val ≤ d.val := T.parent_le d
  have hde : d.val ≤ e.val := T.parent_le e
  have heg : e.val ≤ v.val := T.parent_le v
  have hc : c.val ≠ 0 := by omega
  have hd : d.val ≠ 0 := by omega
  have he : e.val ≠ 0 := by omega
  have hv : v.val ≠ 0 := by omega
  exact hp (T.path5_of_chain a b c d e v
    (T.parent_ancestor b) (T.parent_ancestor c) (T.parent_ancestor d)
    (T.parent_ancestor e) (T.parent_ancestor v)
    (T.decreases b hb) (T.decreases c hc) (T.decreases d hd)
    (T.decreases e he) (T.decreases v hv))

theorem children_card_le_one_deep (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (p : Fin T.n) (hp : T.parent p ≠ T.root) : (T.children p).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hn
  obtain ⟨ha0,ha'⟩ := (T.mem_children a p).mp ha
  obtain ⟨hb0,hb'⟩ := (T.mem_children b p).mp hb
  have hpa : p ≠ a := ha' ▸ T.child_parent_ne ha0
  have hpb : p ≠ b := hb' ▸ T.child_parent_ne hb0
  have hl : IsLCA T p a b := by
    simpa only [ha'] using T.siblings_lca (ha'.trans hb'.symm) hn
  have hbranch : T.Branch p := ⟨a,b,hpa,hpb,hl⟩
  rcases T.noF2_branch_ancestors hf hbranch (T.parent p) (T.parent_ancestor p) with h|h
  · exact hp h
  · have hp0 : p ≠ T.root := by
      intro he
      exact hp (by rw [he,T.parent_root])
    exact T.child_parent_ne hp0 h

noncomputable def sphere (T : RootedTree) : Nat → Finset (Fin T.n)
  | 0 => {T.root}
  | k+1 => (T.sphere k).biUnion T.children

theorem mem_sphere_succ (T : RootedTree) (k : Nat) (v : Fin T.n)
    (hv : v ≠ T.root) (hp : T.parent v ∈ T.sphere k) :
    v ∈ T.sphere (k+1) := by
  classical
  exact Finset.mem_biUnion.mpr
    ⟨T.parent v,hp,(T.mem_children v _).mpr ⟨hv,rfl⟩⟩

theorem sphere_succ_parent (T : RootedTree) (k : Nat) {v : Fin T.n}
    (hv : v ∈ T.sphere (k+1)) : v ≠ T.root ∧ T.parent v ∈ T.sphere k := by
  classical
  obtain ⟨p,hp,hv'⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨hn,he⟩ := (T.mem_children v p).mp hv'
  exact ⟨hn,by rw [he]; exact hp⟩

theorem exists_sphere_of_iterate (T : RootedTree) (k : Nat) (v : Fin T.n)
    (h : (T.parent^[k]) v = T.root) : ∃ j ≤ k, v ∈ T.sphere j := by
  classical
  induction k generalizing v with
  | zero => exact ⟨0,le_rfl,by simpa [sphere] using h⟩
  | succ k ih =>
    by_cases hv : v = T.root
    · exact ⟨0,by omega,by simp [sphere,hv]⟩
    · have hh : (T.parent^[k]) (T.parent v) = T.root := by
        simpa only [Function.iterate_succ_apply] using h
      obtain ⟨j,hj,hm⟩ := ih (T.parent v) hh
      exact ⟨j+1,by omega,T.mem_sphere_succ j v hv hm⟩

theorem children_union_le_one (T : RootedTree) (s : Finset (Fin T.n))
    (h : ∀ p ∈ s, (T.children p).card ≤ 1) :
    (s.biUnion T.children).card ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hc := h a (by simp)
    have hh := ih (fun p hp => h p (by simp [hp]))
    have hu := Finset.card_union_le (T.children a) (s.biUnion T.children)
    rw [Finset.biUnion_insert,Finset.card_insert_of_notMem ha]
    omega

theorem sphere_deep (T : RootedTree) (k : Nat) (v : Fin T.n)
    (hv : v ∈ T.sphere (k+2)) : T.parent v ≠ T.root := by
  have hh := T.sphere_succ_parent (k+1) hv
  exact (T.sphere_succ_parent k hh.2).1

theorem deep_binary_size (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hp : ¬ Embeds (Shape.path 5).tree T) : T.n ≤ 15 := by
  classical
  have h0 : (T.sphere 0).card ≤ 1 := by simp [sphere]
  have h1 : (T.sphere 1).card ≤ 2 := by
    have hh := T.children_union_bound hs (T.sphere 0)
    change (T.sphere 1).card ≤ 2*(T.sphere 0).card at hh
    omega
  have h2 : (T.sphere 2).card ≤ 4 := by
    have hh := T.children_union_bound hs (T.sphere 1)
    change (T.sphere 2).card ≤ 2*(T.sphere 1).card at hh
    omega
  have h3 : (T.sphere 3).card ≤ 4 := by
    have hh := T.children_union_le_one (T.sphere 2)
      (fun p hp' => T.children_card_le_one_deep hf p (T.sphere_deep 0 p hp'))
    change (T.sphere 3).card ≤ (T.sphere 2).card at hh
    omega
  have h4 : (T.sphere 4).card ≤ 4 := by
    have hh := T.children_union_le_one (T.sphere 3)
      (fun p hp' => T.children_card_le_one_deep hf p (T.sphere_deep 1 p hp'))
    change (T.sphere 4).card ≤ (T.sphere 3).card at hh
    omega
  let U := (((T.sphere 0 ∪ T.sphere 1) ∪ T.sphere 2) ∪ T.sphere 3) ∪ T.sphere 4
  have hsub : (Finset.univ : Finset (Fin T.n)) ⊆ U := by
    intro v _
    have hv : (T.parent^[4]) v = T.root := T.parent_four_eq_root hp v
    obtain ⟨j,hj,hv'⟩ := T.exists_sphere_of_iterate 4 v hv
    interval_cases j <;> simp_all [U]
  have hc := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (T.sphere 0) (T.sphere 1)
  have hu2 := Finset.card_union_le (T.sphere 0 ∪ T.sphere 1) (T.sphere 2)
  have hu3 := Finset.card_union_le ((T.sphere 0 ∪ T.sphere 1) ∪ T.sphere 2) (T.sphere 3)
  have hu4 := Finset.card_union_le (((T.sphere 0 ∪ T.sphere 1) ∪ T.sphere 2) ∪ T.sphere 3) (T.sphere 4)
  change (Finset.univ : Finset (Fin T.n)).card ≤ U.card at hc
  dsimp only [U] at hc
  rw [Finset.card_univ,Fintype.card_fin] at hc
  omega

end RootedTree

theorem starForkThirdBound_path : StarForkThirdBound .path := by
  intro len seq hb hl h0 h1 h2
  let f : Fin (len-3) → Fin len := fun i => ⟨i.val+3,by have := i.isLt; omega⟩
  let tail : Fin (len-3) → RootedTree := seq ∘ f
  have hs : ∀ i, ¬ Embeds Shape.star3.tree (tail i) := by
    intro i hi
    apply hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h0] using hi
  have hf : ∀ i, ¬ Embeds (Shape.fork 2 1 1).tree (tail i) := by
    intro i hi
    apply hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h1] using hi
  have hp : ∀ i, ¬ Embeds (Shape.path 5).tree (tail i) := by
    intro i hi
    apply hb.2 ⟨2,by omega⟩ (f i) (by change 2 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h2,Openings.ThirdPattern.tree] using hi
  have hh := Openings.bounded_bad_length tail
    (fun i j hij => hb.2 (f i) (f j) (by
      change i.val+3 < j.val+3
      have h : i.val < j.val := hij
      omega))
    (fun i => (tail i).deep_binary_size (hs i) (hf i) (hp i))
  have hnum : 16 * (15 : Nat).factorial + 3 ≤ TargetBound := by
    unfold TargetBound
    norm_num
  omega

end WeakTree3
