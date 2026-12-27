import Tree3RootSplit

/-! Construct the two-limb partitions from the forbidden patterns. -/
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

namespace Spoke
variable {T : RootedTree} {k : Nat}

theorem mem_all_ancestor (P : Spoke T k) {u : Fin T.n}
    (hu : u ∈ (Limb.ofSpoke P).all) : Ancestor T P.w u := by
  rcases ((Limb.ofSpoke P).mem_all u).mp hu with ⟨i,hi⟩
  cases i with
  | head =>
    have he : u = P.w := Finset.mem_singleton.mp hi
    rw [he]; exact T.ancestor_refl _
  | left => exact (P.belowL u hi).1
  | right => exact (P.belowR u hi).1

theorem mem_all_nonroot (P : Spoke T k) {u : Fin T.n}
    (hu : u ∈ (Limb.ofSpoke P).all) : u ≠ T.root := by
  intro he
  have hh := P.mem_all_ancestor hu
  rw [he] at hh
  exact P.nw (T.ancestor_antisymm hh (T.root_ancestor _))

theorem mem_all_of_ancestor (P : Spoke T k) {u : Fin T.n}
    (hu : Ancestor T P.w u) : u ∈ (Limb.ofSpoke P).all := by
  apply ((Limb.ofSpoke P).mem_all _).mpr
  rcases P.cover u hu with he|he|he
  · exact ⟨.head,by change u ∈ ({P.w} : Finset _); simp [he]⟩
  · exact ⟨.left,he⟩
  · exact ⟨.right,he⟩

noncomputable def outside (P : Spoke T k) : Finset (Fin T.n) :=
  Finset.univ.filter (fun u => T.Incomp P.w u)

theorem mem_outside (P : Spoke T k) (u : Fin T.n) :
    u ∈ P.outside ↔ T.Incomp P.w u := by
  classical
  simp [outside]

theorem outside_chain (P : Spoke T k)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hu : ∀ z, z ≠ T.root → T.Branch z → z = P.w) :
    ∀ u ∈ P.outside, ∀ v ∈ P.outside, (Ancestor T u v ↔ u.val ≤ v.val) := by
  classical
  intro u hu' v hv'
  have hi := (P.mem_outside u).mp hu'
  have hj := (P.mem_outside v).mp hv'
  have hc : Ancestor T u v ∨ Ancestor T v u := by
    by_contra hn
    have huv : T.Incomp u v := ⟨fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩
    obtain ⟨z,hz⟩ := T.lca_exists u v
    obtain ⟨hzu,hzv⟩ := lca_proper_of_incomp hz huv
    have hb : T.Branch z := ⟨u,v,hzu,hzv,hz⟩
    have hr : z = T.root := by
      by_contra hr
      have he := hu z hr hb
      exact hi.1 (he ▸ hz.1)
    have hwu := noF2_outside_lca T hf P.branch hi
    have hwv := noF2_outside_lca T hf P.branch hj
    have nw : T.root ≠ P.w := Ne.symm P.nw
    have nu : T.root ≠ u := by
      intro he
      exact hi.2 (he ▸ T.root_ancestor _)
    have nv : T.root ≠ v := by
      intro he
      exact hj.2 (he ▸ T.root_ancestor _)
    exact hs (star_of_three_branches T T.root P.w u v nw nu nv hwu hwv
      (by simpa only [hr] using hz))
  rcases hc with hc|hc
  · exact iff_of_true hc (T.ancestor_le hc)
  · constructor
    · exact T.ancestor_le
    · intro hh
      have he := Fin.ext (Nat.le_antisymm hh (T.ancestor_le hc))
      rw [he]
      exact T.ancestor_refl _

noncomputable def splitWithOutside (P : Spoke T k)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hu : ∀ z, z ≠ T.root → T.Branch z → z = P.w) : RootSplit T where
  A := Limb.ofSpoke P
  B := Limb.ofChain P.outside (P.outside_chain hs hf hu)
  cover := by
    classical
    intro u
    by_cases he : u = T.root
    · exact Or.inl he
    right
    by_cases hw : Ancestor T P.w u
    · exact Or.inl (P.mem_all_of_ancestor hw)
    right
    have hn : ¬ Ancestor T u P.w := by
      intro hh
      rcases noF2_branch_ancestors T hf P.branch u hh with hr|hr
      · exact he hr
      · exact hw (hr ▸ T.ancestor_refl _)
    have hm : u ∈ P.outside := (P.mem_outside _).mpr ⟨hw,hn⟩
    apply ((Limb.ofChain P.outside (P.outside_chain hs hf hu)).mem_all u).mpr
    exact ⟨.head,hm⟩
  nonrootA := fun u hu => P.mem_all_nonroot hu
  nonrootB := by
    intro u hu'
    have hm : u ∈ P.outside := by
      obtain ⟨i,hi⟩ := ((Limb.ofChain P.outside (P.outside_chain hs hf hu)).mem_all u).mp hu'
      cases i with
      | head => exact hi
      | left => exact False.elim (Finset.notMem_empty _ hi)
      | right => exact False.elim (Finset.notMem_empty _ hi)
    intro he
    have hh := (P.mem_outside u).mp hm
    exact hh.2 (he ▸ T.root_ancestor _)
  cross := by
    intro u hu' v hv
    have hwu := P.mem_all_ancestor hu'
    have hm : v ∈ P.outside := by
      obtain ⟨i,hi⟩ := ((Limb.ofChain P.outside (P.outside_chain hs hf hu)).mem_all v).mp hv
      cases i with
      | head => exact hi
      | left => exact False.elim (Finset.notMem_empty _ hi)
      | right => exact False.elim (Finset.notMem_empty _ hi)
    exact incomp_symm (incomp_desc_right (incomp_symm ((P.mem_outside _).mp hm)) hwu)

end Spoke

namespace RootSplit
variable {T : RootedTree} {k : Nat}

noncomputable def ofSpokes (P Q : Spoke T k)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hne : P.w ≠ Q.w) : RootSplit T where
  A := Limb.ofSpoke P
  B := Limb.ofSpoke Q
  cover := by
    classical
    have hp := nonroot_branch_is_child T hf P.branch P.nw
    have hq := nonroot_branch_is_child T hf Q.branch Q.nw
    have hp' := ((T.mem_children _ _).mp hp).2
    have hq' := ((T.mem_children _ _).mp hq).2
    have hl : IsLCA T T.root P.w Q.w := by
      simpa only [hp'] using T.siblings_lca (hp'.trans hq'.symm) hne
    have hi : T.Incomp P.w Q.w := proper_lca_incomp hl
      (Ne.symm P.nw) (Ne.symm Q.nw)
    intro u
    by_cases he : u = T.root
    · exact Or.inl he
    right
    by_cases hp_u : Ancestor T P.w u
    · exact Or.inl (P.mem_all_of_ancestor hp_u)
    by_cases hq_u : Ancestor T Q.w u
    · exact Or.inr (Q.mem_all_of_ancestor hq_u)
    have hu_p : ¬ Ancestor T u P.w := by
      intro hh
      rcases noF2_branch_ancestors T hf P.branch u hh with hh|hh
      · exact he hh
      · exact hp_u (hh ▸ T.ancestor_refl _)
    have hu_q : ¬ Ancestor T u Q.w := by
      intro hh
      rcases noF2_branch_ancestors T hf Q.branch u hh with hh|hh
      · exact he hh
      · exact hq_u (hh ▸ T.ancestor_refl _)
    have hpu : IsLCA T T.root P.w u := noF2_outside_lca T hf P.branch ⟨hp_u,hu_p⟩
    have hqu : IsLCA T T.root Q.w u := noF2_outside_lca T hf Q.branch ⟨hq_u,hu_q⟩
    exact False.elim (hs (star_of_three_branches T T.root P.w Q.w u
      (Ne.symm P.nw) (Ne.symm Q.nw) (Ne.symm he) hl hpu hqu))
  nonrootA := fun u hu => P.mem_all_nonroot hu
  nonrootB := fun u hu => Q.mem_all_nonroot hu
  cross := by
    intro u hu v hv
    have hp := P.mem_all_ancestor hu
    have hq := Q.mem_all_ancestor hv
    have hqp : T.Incomp Q.w P.w := by
      have hp' := nonroot_branch_is_child T hf P.branch P.nw
      have hq' := nonroot_branch_is_child T hf Q.branch Q.nw
      have he := ((T.mem_children _ _).mp hq').2
      have he' := ((T.mem_children _ _).mp hp').2
      exact proper_lca_incomp
        (by simpa only [he] using T.siblings_lca (he.trans he'.symm) hne.symm)
        (Ne.symm Q.nw) (Ne.symm P.nw)
    exact incomp_desc_right (incomp_symm (incomp_desc_right hqp hp)) hq

end RootSplit
end WeakTree3.RootedTree
