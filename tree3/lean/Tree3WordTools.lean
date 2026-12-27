import Tree3Comb
import Tree3Colored

/-! Binary spine words for S3,F(0,2,2)-free comb trees. -/
set_option maxHeartbeats 12000000
open scoped BigOperators
namespace WeakTree3.RootedTree

noncomputable def spineAt (T : RootedTree) (i : Fin T.spine.card) : Fin T.n :=
  ((T.spine.orderIsoOfFin rfl) i).val

theorem mem_spineAt (T : RootedTree) (i : Fin T.spine.card) : T.spineAt i ∈ T.spine :=
  ((T.spine.orderIsoOfFin rfl) i).property

theorem spineAt_injective (T : RootedTree) : Function.Injective T.spineAt := by
  intro i j h
  have h' : ((T.spine.orderIsoOfFin rfl) i) = ((T.spine.orderIsoOfFin rfl) j) :=
    Subtype.ext h
  exact ((T.spine.orderIsoOfFin rfl).injective h')

theorem spineAt_val_strictMono (T : RootedTree) {i j : Fin T.spine.card} (hij : i < j) :
    (T.spineAt i).val < (T.spineAt j).val := by
  have hle := (T.spine.orderIsoOfFin rfl).strictMono hij
  exact hle

theorem spineAt_val_le_iff (T : RootedTree) (i j : Fin T.spine.card) :
    (T.spineAt i).val ≤ (T.spineAt j).val ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hlt
    have hji : j < i := by
      have hle' : j.val ≤ i.val := Fin.le_def.mp (le_of_not_ge hlt)
      have hne : j ≠ i := by
        intro he
        subst j
        exact hlt le_rfl
      have hne' : j.val ≠ i.val := fun he => hne (Fin.ext he)
      exact Fin.lt_def.mpr (by omega)
    have := spineAt_val_strictMono T hji
    omega
  · intro h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact le_of_lt (spineAt_val_strictMono T hlt)
    · exact le_rfl

theorem root_mem_spine_of_two_le (T : RootedTree) (hn : 2 ≤ T.n) :
    T.root ∈ T.spine := by
  classical
  apply (T.mem_spine _).mpr
  refine ⟨⟨1, by omega⟩, T.root_ancestor _, ?_⟩
  intro h
  have hh := congrArg Fin.val h
  change (0 : Nat) = 1 at hh
  omega

theorem spineAt_root_of_two_le (T : RootedTree) (hn : 2 ≤ T.n) :
    T.spineAt ⟨0, by
      have hpos : 0 < T.spine.card := Finset.card_pos.mpr ⟨T.root, T.root_mem_spine_of_two_le hn⟩
      simpa using hpos⟩ = T.root := by
  classical
  let i0 : Fin T.spine.card := ⟨0, by
    have hpos : 0 < T.spine.card := Finset.card_pos.mpr ⟨T.root, T.root_mem_spine_of_two_le hn⟩
    simpa using hpos⟩
  let e := T.spine.orderIsoOfFin rfl
  let ir : Fin T.spine.card := e.symm ⟨T.root, T.root_mem_spine_of_two_le hn⟩
  have hle : i0 ≤ ir := by
    change (0 : Nat) ≤ ir.val
    exact Nat.zero_le _
  have hval_le : (T.spineAt i0).val ≤ (T.spineAt ir).val := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact le_of_lt (spineAt_val_strictMono T hlt)
    · rw [heq]
  have hirval : (T.spineAt ir).val = 0 := by
    have hsp : T.spineAt ir = T.root := by
      change (e ir).val = T.root
      have : e ir = ⟨T.root, T.root_mem_spine_of_two_le hn⟩ := by
        dsimp [ir]
        exact e.apply_symm_apply _
      rw [this]
    exact congrArg Fin.val hsp
  have hzero : (T.spineAt i0).val = 0 := by omega
  exact Fin.ext hzero

-- The next spine vertex is the parent-child child of the previous one.
theorem spineAt_succ_parent (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card) :
    T.parent (T.spineAt ⟨i.val + 1, hi⟩) = T.spineAt i := by
  classical
  let j : Fin T.spine.card := ⟨i.val + 1, hi⟩
  let v := T.spineAt j
  have hvsp : v ∈ T.spine := T.mem_spineAt j
  have hvint : T.Internal v := (T.mem_spine _).mp hvsp
  obtain ⟨w, hvw, hne⟩ := hvint
  have hv0 : v ≠ T.root := by
    intro hroot
    have hlt := spineAt_val_strictMono T (i := i) (j := j)
      (by change i.val < i.val + 1; omega)
    have hvval : v.val = 0 := congrArg Fin.val hroot
    omega
  have hpMem : T.parent v ∈ T.spine := T.parent_mem_spine v hv0
  let p := T.parent v
  let e := T.spine.orderIsoOfFin rfl
  let ip : Fin T.spine.card := e.symm ⟨p, hpMem⟩
  have hspip : T.spineAt ip = p := by
    dsimp [spineAt, ip]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hpMem⟩)
  have hp_lt_val : p.val < v.val := by
    have hle := T.parent_le v
    have hne' : p.val ≠ v.val := by
      intro he
      exact T.child_parent_ne hv0 (Fin.ext he)
    omega
  have hip_le_j : ip ≤ j :=
    (spineAt_val_le_iff T ip j).mp (by
      rw [hspip]
      exact le_of_lt hp_lt_val)
  have hip_ne_j : ip ≠ j := by
    intro he
    have : p = v := by rw [← hspip, he]
    exact T.child_parent_ne hv0 this
  have hip_lt_j : ip < j := lt_of_le_of_ne hip_le_j hip_ne_j
  have hip_val_lt : ip.val < j.val := Fin.lt_def.mp hip_lt_j
  have hnot_lt_i : ¬ ip.val < i.val := by
    intro hlt
    have hanc_p_i : Ancestor T p (T.spineAt i) := by
      apply (T.spine_chain hf p hpMem (T.spineAt i) (T.mem_spineAt i)).mpr
      rw [← hspip]
      exact le_of_lt (spineAt_val_strictMono T (i := ip) (j := i) (by change ip.val < i.val; exact hlt))
    have hanc_i_v : Ancestor T (T.spineAt i) v := by
      apply (T.spine_chain hf (T.spineAt i) (T.mem_spineAt i) v hvsp).mpr
      exact le_of_lt (spineAt_val_strictMono T (i := i) (j := j) (by change i.val < i.val + 1; omega))
    have hi_ne_v : T.spineAt i ≠ v := by
      intro he
      have hfin : i = j := spineAt_injective T he
      have hv := congrArg Fin.val hfin
      change i.val = i.val + 1 at hv
      omega
    have hanc_i_p : Ancestor T (T.spineAt i) p := T.ancestor_to_parent hanc_i_v hi_ne_v
    have heq : p = T.spineAt i := T.ancestor_antisymm hanc_p_i hanc_i_p
    have hj_eq : ip = i := by
      apply spineAt_injective T
      rw [hspip, heq]
    have hv := congrArg Fin.val hj_eq
    change ip.val = i.val at hv
    omega
  have hip_val_le : ip.val ≤ i.val := by
    have hjv : j.val = i.val + 1 := rfl
    omega
  have hip_val_ge : i.val ≤ ip.val := by omega
  have hip_eq : ip = i := Fin.ext (by omega)
  change T.parent v = T.spineAt i
  change p = T.spineAt i
  rw [← hspip, hip_eq]

noncomputable def wordBit (T : RootedTree) (i : Fin T.spine.card) : Nat :=
  (T.children (T.spineAt i)).card - 1

noncomputable def wordOnes (T : RootedTree) : Nat :=
  (Finset.univ.filter (fun i : Fin T.spine.card => T.wordBit i = 1)).card

noncomputable def wordLen (T : RootedTree) : Nat := T.spine.card

theorem spine_children_pos (T : RootedTree) (i : Fin T.spine.card) :
    1 ≤ (T.children (T.spineAt i)).card := by
  classical
  have hi := (T.mem_spine _).mp (T.mem_spineAt i)
  obtain ⟨v, hv, hne⟩ := hi
  obtain ⟨a, ha, _⟩ := T.child_on_path hv hne
  exact Finset.card_pos.mpr ⟨a, ha⟩

theorem wordBit_zero_or_one (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T)
    (i : Fin T.spine.card) :
    T.wordBit i = 0 ∨ T.wordBit i = 1 := by
  have hle : (T.children (T.spineAt i)).card ≤ 2 :=
    T.children_card_le_two hs (T.spineAt i)
  have hpos := T.spine_children_pos i
  unfold wordBit
  omega

theorem children_card_eq_one_add_wordBit (T : RootedTree) (i : Fin T.spine.card) :
    (T.children (T.spineAt i)).card = 1 + T.wordBit i := by
  have hpos := T.spine_children_pos i
  unfold wordBit
  omega

theorem children_card_eq_one_or_two (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T)
    (i : Fin T.spine.card) :
    (T.children (T.spineAt i)).card = 1 ∨ (T.children (T.spineAt i)).card = 2 := by
  have hpos := T.spine_children_pos i
  have hle := T.children_card_le_two hs (T.spineAt i)
  omega

theorem next_spine_mem_children (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card) :
    T.spineAt ⟨i.val + 1, hi⟩ ∈ T.children (T.spineAt i) := by
  apply (T.mem_children _ _).mpr
  refine ⟨?_, T.spineAt_succ_parent hf i hi⟩
  intro hroot
  have hvval : (T.spineAt ⟨i.val + 1, hi⟩).val = 0 := congrArg Fin.val hroot
  have hlt := spineAt_val_strictMono T (i := i) (j := ⟨i.val + 1, hi⟩)
    (by change i.val < i.val + 1; omega)
  omega

theorem other_child_leaf (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card)
    {u : Fin T.n} (hu : u ∈ T.children (T.spineAt i))
    (hne : u ≠ T.spineAt ⟨i.val + 1, hi⟩) : T.Leaf u := by
  classical
  by_contra hleaf
  have husp : u ∈ T.spine := (T.mem_spine u).mpr ((T.internal_iff_not_leaf u).mpr hleaf)
  let e := T.spine.orderIsoOfFin rfl
  let iu : Fin T.spine.card := e.symm ⟨u, husp⟩
  have hspu : T.spineAt iu = u := by
    dsimp [spineAt, iu]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨u, husp⟩)
  have hchild : T.parent u = T.spineAt i := ((T.mem_children u _).mp hu).2
  have hu0 : u ≠ T.root := ((T.mem_children u _).mp hu).1
  have hu_gt : (T.spineAt i).val < u.val := by
    have hple := T.parent_le u
    rw [hchild] at hple
    have hneval : (T.spineAt i).val ≠ u.val := by
      intro he
      exact T.child_parent_ne hu0 (by rw [hchild]; exact Fin.ext he)
    omega
  have hiu_gt_i : i < iu := by
    have hle : i ≤ iu := (spineAt_val_le_iff T i iu).mp (by rw [hspu]; exact le_of_lt hu_gt)
    refine lt_of_le_of_ne hle ?_
    intro he
    have hui : u = T.spineAt i := by rw [← hspu, ← he]
    exact T.child_parent_ne hu0 (by rw [hchild, hui])
  let j : Fin T.spine.card := ⟨i.val + 1, hi⟩
  have hiu_ne_j : iu ≠ j := by
    intro he
    apply hne
    rw [← hspu, he]
  have hj_lt_iu : j < iu := by
    have hgtv : (j : Nat) < iu.val := by
      have hlt : i.val < iu.val := Fin.lt_def.mp hiu_gt_i
      have hneval : iu.val ≠ i.val + 1 := fun h => hiu_ne_j (Fin.ext h)
      change i.val + 1 < iu.val
      omega
    exact Fin.lt_def.mpr hgtv
  have hanc_j_u : Ancestor T (T.spineAt j) u := by
    apply (T.spine_chain hf (T.spineAt j) (T.mem_spineAt j) u husp).mpr
    rw [← hspu]
    exact le_of_lt (spineAt_val_strictMono T hj_lt_iu)
  have hanc_j_parent : Ancestor T (T.spineAt j) (T.spineAt i) := by
    have hne_ju : T.spineAt j ≠ u := by
      intro he
      have hfin : j = iu := by
        apply spineAt_injective T
        rw [he]
        exact hspu.symm
      exact (ne_of_lt hj_lt_iu) hfin
    have h := T.ancestor_to_parent hanc_j_u hne_ju
    simpa [hchild] using h
  have hanc_i_j : Ancestor T (T.spineAt i) (T.spineAt j) := by
    apply (T.spine_chain hf (T.spineAt i) (T.mem_spineAt i) (T.spineAt j) (T.mem_spineAt j)).mpr
    exact le_of_lt (spineAt_val_strictMono T (i := i) (j := j) (by change i.val < i.val + 1; omega))
  have heq := T.ancestor_antisymm hanc_i_j hanc_j_parent
  have hij : T.spineAt i = T.spineAt j := heq
  have hfij := spineAt_injective T hij
  have hv := congrArg Fin.val hfij
  change i.val = i.val + 1 at hv
  omega

theorem last_spine_children_leaf (T : RootedTree)
    (i : Fin T.spine.card) (hlast : i.val + 1 = T.spine.card)
    {u : Fin T.n} (hu : u ∈ T.children (T.spineAt i)) : T.Leaf u := by
  classical
  by_contra hleaf
  have husp : u ∈ T.spine := (T.mem_spine u).mpr ((T.internal_iff_not_leaf u).mpr hleaf)
  let e := T.spine.orderIsoOfFin rfl
  let iu : Fin T.spine.card := e.symm ⟨u, husp⟩
  have hspu : T.spineAt iu = u := by
    dsimp [spineAt, iu]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨u, husp⟩)
  have hchild : T.parent u = T.spineAt i := ((T.mem_children u _).mp hu).2
  have hu0 : u ≠ T.root := ((T.mem_children u _).mp hu).1
  have hu_gt : (T.spineAt i).val < u.val := by
    have hple := T.parent_le u
    rw [hchild] at hple
    have hneval : (T.spineAt i).val ≠ u.val := by
      intro he
      have huv : T.spineAt i = u := Fin.ext he
      exact T.child_parent_ne hu0 (by rw [hchild]; exact huv)
    omega
  have hle : i ≤ iu := (spineAt_val_le_iff T i iu).mp (by rw [hspu]; exact le_of_lt hu_gt)
  have hlt : i < iu := lt_of_le_of_ne hle (by
    intro he
    have huv : T.spineAt i = u := by rw [← hspu, he]
    exact T.child_parent_ne hu0 (by rw [hchild]; exact huv))
  have hv := Fin.lt_def.mp hlt
  have := iu.isLt
  omega

noncomputable def sideLeaf (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card)
    (hb : T.wordBit i = 1) : Fin T.n :=
  let D := (T.children (T.spineAt i)).erase (T.spineAt ⟨i.val + 1, hi⟩)
  if h : D.Nonempty then D.min' h else T.spineAt ⟨i.val + 1, hi⟩

theorem sideLeaf_erase_card (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card)
    (hb : T.wordBit i = 1) :
    ((T.children (T.spineAt i)).erase (T.spineAt ⟨i.val + 1, hi⟩)).card = 1 := by
  classical
  have hmem : T.spineAt ⟨i.val + 1, hi⟩ ∈ T.children (T.spineAt i) :=
    T.next_spine_mem_children hf i hi
  have hc := T.children_card_eq_one_add_wordBit i
  rw [hb] at hc
  rw [Finset.card_erase_of_mem hmem, hc]

theorem sideLeaf_mem_erase (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card)
    (hb : T.wordBit i = 1) :
    T.sideLeaf hs hf i hi hb ∈
      (T.children (T.spineAt i)).erase (T.spineAt ⟨i.val + 1, hi⟩) := by
  classical
  let D := (T.children (T.spineAt i)).erase (T.spineAt ⟨i.val + 1, hi⟩)
  have hcard : D.card = 1 := T.sideLeaf_erase_card hf i hi hb
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  have hdef : T.sideLeaf hs hf i hi hb = D.min' hne := by
    dsimp [sideLeaf]
    rw [dif_pos hne]
  rw [hdef]
  exact Finset.min'_mem D hne

theorem sideLeaf_mem_children (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card)
    (hb : T.wordBit i = 1) :
    T.sideLeaf hs hf i hi hb ∈ T.children (T.spineAt i) :=
  (Finset.mem_erase.mp (T.sideLeaf_mem_erase hs hf i hi hb)).2

theorem sideLeaf_ne_next (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card)
    (hb : T.wordBit i = 1) :
    T.sideLeaf hs hf i hi hb ≠ T.spineAt ⟨i.val + 1, hi⟩ :=
  (Finset.mem_erase.mp (T.sideLeaf_mem_erase hs hf i hi hb)).1

theorem sideLeaf_leaf (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card)
    (hb : T.wordBit i = 1) :
    T.Leaf (T.sideLeaf hs hf i hi hb) :=
  T.other_child_leaf hs hf i hi (T.sideLeaf_mem_children hs hf i hi hb)
    (T.sideLeaf_ne_next hs hf i hi hb)

theorem sideLeaf_unique (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card)
    (hb : T.wordBit i = 1)
    {u : Fin T.n} (hu : u ∈ T.children (T.spineAt i))
    (hne : u ≠ T.spineAt ⟨i.val + 1, hi⟩) :
    u = T.sideLeaf hs hf i hi hb := by
  classical
  let D := (T.children (T.spineAt i)).erase (T.spineAt ⟨i.val + 1, hi⟩)
  have hcard : D.card = 1 := T.sideLeaf_erase_card hf i hi hb
  have huD : u ∈ D := Finset.mem_erase.mpr ⟨hne, hu⟩
  have hsD : T.sideLeaf hs hf i hi hb ∈ D := T.sideLeaf_mem_erase hs hf i hi hb
  exact Finset.card_le_one.mp (by omega : D.card ≤ 1) u huD
    (T.sideLeaf hs hf i hi hb) hsD

-- Card one: a non-last spine vertex has no side leaf when its bit is zero.
theorem child_eq_next_of_wordBit_zero (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i : Fin T.spine.card) (hi : i.val + 1 < T.spine.card)
    (hb : T.wordBit i = 0) {u : Fin T.n}
    (hu : u ∈ T.children (T.spineAt i)) :
    u = T.spineAt ⟨i.val + 1, hi⟩ := by
  classical
  have hmem := T.next_spine_mem_children hf i hi
  have hcard : (T.children (T.spineAt i)).card = 1 := by
    have hc := T.children_card_eq_one_add_wordBit i
    omega
  have hsingle : ∀ x ∈ T.children (T.spineAt i), x = T.spineAt ⟨i.val + 1, hi⟩ := by
    intro x hx
    exact Finset.card_le_one.mp (by omega : (T.children (T.spineAt i)).card ≤ 1) x hx (T.spineAt ⟨i.val + 1, hi⟩) hmem
  exact hsingle u hu

-- Counting vertices from the spine and its side leaves.
theorem spine_biUnion_children (T : RootedTree) (hn : 2 ≤ T.n) :
    T.spine.biUnion T.children = Finset.univ.erase T.root := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, hvch⟩ := Finset.mem_biUnion.mp hv
    have hv' := (T.mem_children v w).mp hvch
    exact Finset.mem_erase.mpr ⟨hv'.1, Finset.mem_univ v⟩
  · intro hv
    have hv' := Finset.mem_erase.mp hv
    have hp : T.parent v ∈ T.spine := T.parent_mem_spine v hv'.1
    have hvch : v ∈ T.children (T.parent v) :=
      (T.mem_children v (T.parent v)).mpr ⟨hv'.1, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨T.parent v, hp, hvch⟩

theorem spine_children_pairwiseDisjoint (T : RootedTree) :
    Set.PairwiseDisjoint (↑T.spine : Set (Fin T.n)) T.children := by
  intro u _ v _ huv
  apply Finset.disjoint_left.mpr
  intro x hxu hxv
  have hp1 := ((T.mem_children x u).mp hxu).2
  have hp2 := ((T.mem_children x v).mp hxv).2
  exact huv (hp1.symm.trans hp2)

theorem spine_children_sum_eq (T : RootedTree) (hn : 2 ≤ T.n) :
    T.spine.sum (fun u => (T.children u).card) = T.n - 1 := by
  classical
  have hcover := T.spine_biUnion_children hn
  have hcard := congrArg Finset.card hcover
  rw [Finset.card_biUnion (T.spine_children_pairwiseDisjoint),
    Finset.card_erase_of_mem (Finset.mem_univ T.root),
    Finset.card_univ, Fintype.card_fin] at hcard
  have hpos := T.nonempty
  omega

theorem sum_children_spineAt_eq (T : RootedTree) :
    (∑ i : Fin T.spine.card, (T.children (T.spineAt i)).card) =
      T.spine.sum (fun u => (T.children u).card) := by
  classical
  let e := T.spine.orderIsoOfFin rfl
  have h := Fintype.sum_equiv e.toEquiv
    (fun i : Fin T.spine.card => (T.children (T.spineAt i)).card)
    (fun x : ↥T.spine => (T.children x.val).card)
    (by intro i; rfl)
  calc
    (Finset.univ.sum (fun i : Fin T.spine.card => (T.children (T.spineAt i)).card))
        = Finset.univ.sum (fun x : ↥T.spine => (T.children x.val).card) := h
    _ = T.spine.attach.sum (fun x => (T.children x.val).card) := by
          rw [← Finset.univ_eq_attach T.spine]
    _ = T.spine.sum (fun u => (T.children u).card) :=
          Finset.sum_attach T.spine (fun u => (T.children u).card)

theorem sum_wordBit_eq_wordOnes (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T) :
    (∑ i : Fin T.spine.card, T.wordBit i) = T.wordOnes := by
  classical
  unfold wordOnes
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hb := T.wordBit_zero_or_one hs i
  rcases hb with h | h <;> simp [h]

theorem word_size (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T)
    (hn : 2 ≤ T.n) :
    T.n = 1 + T.wordLen + T.wordOnes := by
  classical
  have hsum := T.spine_children_sum_eq hn
  have hsum' := T.sum_children_spineAt_eq
  have hleft : (∑ i : Fin T.spine.card, (T.children (T.spineAt i)).card) =
      T.wordLen + T.wordOnes := by
    calc
      (∑ i : Fin T.spine.card, (T.children (T.spineAt i)).card)
          = ∑ i : Fin T.spine.card, (1 + T.wordBit i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact T.children_card_eq_one_add_wordBit i
      _ = (∑ i : Fin T.spine.card, (1 : Nat)) +
            (∑ i : Fin T.spine.card, T.wordBit i) := Finset.sum_add_distrib
      _ = T.wordLen + T.wordOnes := by
            rw [T.sum_wordBit_eq_wordOnes hs]
            simp [wordLen]
  have hpos := T.nonempty
  omega


inductive WordLe : List Nat → List Nat → Prop
  | nil (v : List Nat) : WordLe [] v
  | cons {a b : Nat} {u v : List Nat} : a ≤ b → WordLe u v → WordLe (a :: u) (b :: v)
  | skip {a : Nat} {u v : List Nat} {b : Nat} : WordLe (a :: u) v → WordLe (a :: u) (b :: v)

theorem WordLe.refl (u : List Nat) : WordLe u u := by
  induction u with
  | nil => exact WordLe.nil []
  | cons a u ih => exact WordLe.cons le_rfl ih

theorem WordLe.append_left {u v : List Nat} (h : WordLe u v) : ∀ (w : List Nat), WordLe u (w ++ v) := by
  cases u with
  | nil => intro w; exact WordLe.nil _
  | cons a u =>
      intro w
      induction w with
      | nil => simpa using h
      | cons b w ih => exact WordLe.skip ih

theorem WordLe.append_target {u v : List Nat} (h : WordLe u v) :
    ∀ (w : List Nat), WordLe u (v ++ w) := by
  intro w
  induction h with
  | nil => exact WordLe.nil _
  | cons hab h ih =>
      simp only [List.cons_append]
      exact WordLe.cons hab ih
  | skip h ih =>
      simp only [List.cons_append]
      exact WordLe.skip ih

theorem WordLe.append_right {u v : List Nat} (h : WordLe u v) :
    ∀ (w : List Nat), WordLe (u ++ w) (v ++ w) := by
  intro w
  induction h with
  | nil => exact WordLe.append_left (WordLe.refl w) _
  | cons hab h ih =>
      simp only [List.cons_append]
      exact WordLe.cons hab ih
  | skip h ih =>
      simp only [List.cons_append]
      exact WordLe.skip ih

theorem WordLe.append_append {u v u' v' : List Nat}
    (h1 : WordLe u u') (h2 : WordLe v v') : WordLe (u ++ v) (u' ++ v') := by
  induction h1 with
  | nil => exact WordLe.append_left h2 _
  | cons hab h ih => exact WordLe.cons hab ih
  | skip h ih => exact WordLe.skip ih

theorem exists_strictMono_of_wordLe : ∀ {u v : List Nat}, WordLe u v →
    ∃ f : Fin u.length → Fin v.length, StrictMono f ∧
      ∀ i : Fin u.length, u.get i ≤ v.get (f i) := by
  intro u v h
  induction h with
  | nil v =>
      refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
  | @cons a b u v hab h ih =>
      obtain ⟨f, hfmono, hfle⟩ := ih
      let g : Fin (u.length + 1) → Fin (v.length + 1) := fun i =>
        if h0 : i.val = 0 then ⟨0, Nat.succ_pos _⟩
        else ⟨(f ⟨i.val - 1, by
            have hi : i.val < u.length + 1 := by simpa using i.isLt
            omega⟩).val + 1, by
          have hi : i.val < u.length + 1 := by simpa using i.isLt
          have := (f ⟨i.val - 1, by omega⟩).isLt
          omega⟩
      refine ⟨g, ?_, ?_⟩
      · intro i j hij
        have hijv : i.val < j.val := hij
        have hiLt : i.val < u.length + 1 := by simpa using i.isLt
        have hjLt : j.val < u.length + 1 := by simpa using j.isLt
        dsimp [g]
        by_cases hi : i.val = 0
        · rw [dif_pos hi]
          have hj : j.val ≠ 0 := by omega
          rw [dif_neg hj]
          exact Fin.lt_def.mpr (Nat.succ_pos _)
        · have hj : j.val ≠ 0 := by omega
          rw [dif_neg hi, dif_neg hj]
          have hfkey : (⟨i.val - 1, by omega⟩ : Fin u.length) <
              ⟨j.val - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
          have hlt := hfmono hfkey
          exact Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hlt))
      · intro i
        have hiLt : i.val < u.length + 1 := by simpa using i.isLt
        by_cases hi : i.val = 0
        · have hie : i = 0 := Fin.ext hi
          subst i
          simp [g, List.get_cons_zero, hab]
        · let k : Fin u.length := ⟨i.val - 1, by omega⟩
          have hik : i = k.succ := by
            apply Fin.ext
            dsimp [k]
            omega
          have hg : g i = (f k).succ := by
            apply Fin.ext
            dsimp [g, k]
            rw [dif_neg hi]
          have hget1 : (a :: u).get i = u.get k := by
            rw [hik]
            exact List.get_cons_succ
          have hget2 : (b :: v).get (g i) = v.get (f k) := by
            rw [hg]
            exact List.get_cons_succ
          rw [hget1, hget2]
          exact hfle k
  | @skip a u v b h ih =>
      obtain ⟨f, hfmono, hfle⟩ := ih
      refine ⟨fun i => (f i).succ, ?_, ?_⟩
      · intro i j hij
        exact Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp (hfmono hij)))
      · intro i
        simpa [List.get_cons_succ] using hfle i

noncomputable def word (T : RootedTree) : List Nat :=
  List.ofFn (fun i : Fin T.spine.card => T.wordBit i)

theorem word_length (T : RootedTree) : T.word.length = T.wordLen := by
  simp [word, wordLen]

theorem word_length_eq (T : RootedTree) : T.word.length = T.spine.card := by
  simp [word, wordLen]

theorem word_count_one (T : RootedTree) : T.word.count 1 = T.wordOnes := by
  simp [word, wordOnes, List.count_ofFn]

theorem word_cost_le (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T)
    (hn : 2 ≤ T.n) :
    T.word.length + T.word.count 1 ≤ T.n - 1 := by
  have hsz := T.word_size hs hn
  rw [word_length, word_count_one]
  omega


noncomputable def spineIndex (T : RootedTree) (u : Fin T.n) (hu : u ∈ T.spine) :
    Fin T.spine.card :=
  (T.spine.orderIsoOfFin rfl).symm ⟨u, hu⟩

theorem spineAt_spineIndex (T : RootedTree) (u : Fin T.n) (hu : u ∈ T.spine) :
    T.spineAt (T.spineIndex u hu) = u := by
  dsimp [spineAt, spineIndex]
  exact congrArg Subtype.val ((T.spine.orderIsoOfFin rfl).apply_symm_apply ⟨u, hu⟩)

theorem spineIndex_spineAt (T : RootedTree) (i : Fin T.spine.card) :
    T.spineIndex (T.spineAt i) (T.mem_spineAt i) = i := by
  dsimp [spineIndex, spineAt]
  apply (T.spine.orderIsoOfFin rfl).injective
  exact (T.spine.orderIsoOfFin rfl).apply_symm_apply _

theorem spineAt_ancestor_iff (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (i j : Fin T.spine.card) :
    Ancestor T (T.spineAt i) (T.spineAt j) ↔ i ≤ j := by
  rw [T.spine_chain hf (T.spineAt i) (T.mem_spineAt i)
    (T.spineAt j) (T.mem_spineAt j)]
  exact spineAt_val_le_iff T i j

theorem spineAt_ancestor_nonSpine_iff (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hn : 2 ≤ T.n) {u : Fin T.n} (hu : u ∉ T.spine)
    {j : Fin T.spine.card} (hp : T.parent u = T.spineAt j)
    (i : Fin T.spine.card) :
    Ancestor T (T.spineAt i) u ↔ i ≤ j := by
  constructor
  · intro h
    have hu0 : u ≠ T.root := by
      intro hroot
      apply hu
      rw [hroot]
      exact T.root_mem_spine_of_two_le hn
    have hne : T.spineAt i ≠ u := by
      intro he
      apply hu
      rw [← he]
      exact T.mem_spineAt i
    have hpanc := T.ancestor_to_parent h hne
    rw [hp] at hpanc
    exact (T.spineAt_ancestor_iff hf i j).mp hpanc
  · intro hij
    have ha : Ancestor T (T.spineAt i) (T.spineAt j) :=
      (T.spineAt_ancestor_iff hf i j).mpr hij
    have hb : Ancestor T (T.spineAt j) u := by
      rw [← hp]
      exact T.parent_ancestor u
    exact T.ancestor_trans ha hb

theorem children_spineAt_subset_ancestors (T : RootedTree)
    (i : Fin T.spine.card) {u : Fin T.n} (hu : u ∈ T.children (T.spineAt i)) :
    Ancestor T (T.spineAt i) u := by
  have h := T.parent_ancestor u
  rw [((T.mem_children u _).mp hu).2] at h
  exact h

-- The core parent-map on spine words.
noncomputable def wordMap (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hnS : 2 ≤ S.n)
    (φ : Fin S.spine.card → Fin T.spine.card)
    (hφ : StrictMono φ)
    (hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i))
    (u : Fin S.n) : Fin T.n := by
  classical
  by_cases hu : u ∈ S.spine
  · exact T.spineAt (φ (S.spineIndex u hu))
  · have hu0 : u ≠ S.root := by
      intro hroot
      apply hu
      rw [hroot]
      exact S.root_mem_spine_of_two_le hnS
    have hpar : S.parent u ∈ S.spine := S.parent_mem_spine u hu0
    let ip : Fin S.spine.card := S.spineIndex (S.parent u) hpar
    have hparsp : S.spineAt ip = S.parent u := S.spineAt_spineIndex _ _
    have huchild : u ∈ S.children (S.spineAt ip) := by
      rw [hparsp]
      exact (S.mem_children u (S.parent u)).mpr ⟨hu0, rfl⟩
    by_cases hlt : ip.val + 1 < S.spine.card
    · have hmainne : u ≠ S.spineAt ⟨ip.val + 1, hlt⟩ := by
        intro he
        apply hu
        rw [he]
        exact S.mem_spineAt _
      have hmainmem : S.spineAt ⟨ip.val + 1, hlt⟩ ∈ S.children (S.spineAt ip) :=
        S.next_spine_mem_children hfS ip hlt
      have hcard2 : 2 ≤ (S.children (S.spineAt ip)).card := by
        have hsub : ({u, S.spineAt ⟨ip.val + 1, hlt⟩} : Finset (Fin S.n)) ⊆
            S.children (S.spineAt ip) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact huchild
          · exact hmainmem
        have hc := Finset.card_le_card hsub
        have hpair : ({u, S.spineAt ⟨ip.val + 1, hlt⟩} : Finset (Fin S.n)).card = 2 := by
          have hnot : u ∉ ({S.spineAt ⟨ip.val + 1, hlt⟩} : Finset (Fin S.n)) := by
            simp [hmainne]
          rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
        omega
      have hle2 := S.children_card_le_two hsS (S.spineAt ip)
      have hbS : S.wordBit ip = 1 := by
        have hc := S.children_card_eq_one_add_wordBit ip
        unfold wordBit at hc ⊢
        omega
      have hbT0 := T.wordBit_zero_or_one hsT (φ ip)
      have hbT : T.wordBit (φ ip) = 1 := by
        have := hbit ip
        omega
      have hphi_lt : (φ ip).val + 1 < T.spine.card := by
        let i1 : Fin S.spine.card := ⟨ip.val + 1, hlt⟩
        have hltφ : φ ip < φ i1 := hφ (by change ip.val < ip.val + 1; omega)
        have hv : (φ ip).val < (φ i1).val := hltφ
        have hilt := (φ i1).isLt
        omega
      exact T.sideLeaf hsT hfT (φ ip) hphi_lt hbT
    · have hlast : ip.val + 1 = S.spine.card := by
        have := ip.isLt
        omega
      let CS := S.children (S.spineAt ip)
      let CT := T.children (T.spineAt (φ ip))
      have hcard : CS.card ≤ CT.card := by
        have h1 := S.children_card_eq_one_add_wordBit ip
        have h2 := T.children_card_eq_one_add_wordBit (φ ip)
        have hb := hbit ip
        dsimp [CS, CT]
        omega
      exact (headMap CS CT hcard ⟨u, huchild⟩).val

theorem wordMap_spine (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hnS : 2 ≤ S.n)
    (φ : Fin S.spine.card → Fin T.spine.card)
    (hφ : StrictMono φ)
    (hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i))
    {u : Fin S.n} (hu : u ∈ S.spine) :
    wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u =
      T.spineAt (φ (S.spineIndex u hu)) := by
  classical
  rw [wordMap, dif_pos hu]

theorem spineIndex_congr (T : RootedTree) (u : Fin T.n) (h1 h2 : u ∈ T.spine) :
    T.spineIndex u h1 = T.spineIndex u h2 := by
  dsimp [spineIndex]

theorem wordMap_not_spine_mem_children (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hnS : 2 ≤ S.n)
    (φ : Fin S.spine.card → Fin T.spine.card)
    (hφ : StrictMono φ)
    (hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i))
    {u : Fin S.n} (hu : u ∉ S.spine)
    (hu0 : u ≠ S.root) :
    wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u ∈
      T.children (T.spineAt (φ (S.spineIndex (S.parent u)
        (S.parent_mem_spine u hu0)))) := by
  classical
  unfold wordMap
  rw [dif_neg hu]
  dsimp only
  set q : Fin S.spine.card := S.spineIndex (S.parent u) (S.parent_mem_spine u hu0)
  have hqsp : S.spineAt q = S.parent u := by
    dsimp [q]; exact S.spineAt_spineIndex _ _
  have hqchild : u ∈ S.children (S.spineAt q) := by
    rw [hqsp]
    exact (S.mem_children u (S.parent u)).mpr ⟨hu0, rfl⟩
  split_ifs with hlt
  · have hmainne : u ≠ S.spineAt ⟨q.val + 1, hlt⟩ := by
      intro he; apply hu; rw [he]; exact S.mem_spineAt _
    have hmainmem : S.spineAt ⟨q.val + 1, hlt⟩ ∈ S.children (S.spineAt q) :=
      S.next_spine_mem_children hfS q hlt
    have hcard2 : 2 ≤ (S.children (S.spineAt q)).card := by
      have hsub : ({u, S.spineAt ⟨q.val + 1, hlt⟩} : Finset (Fin S.n)) ⊆
          S.children (S.spineAt q) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hqchild
        · exact hmainmem
      have hc := Finset.card_le_card hsub
      have hpair : ({u, S.spineAt ⟨q.val + 1, hlt⟩} : Finset (Fin S.n)).card = 2 := by
        have hnot : u ∉ ({S.spineAt ⟨q.val + 1, hlt⟩} : Finset (Fin S.n)) := by
          simp [hmainne]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
      omega
    have hle2 := S.children_card_le_two hsS (S.spineAt q)
    have hbS : S.wordBit q = 1 := by
      have hc := S.children_card_eq_one_add_wordBit q
      unfold wordBit at hc ⊢
      omega
    have hbT0 := T.wordBit_zero_or_one hsT (φ q)
    have hbitq := hbit q
    have hbT : T.wordBit (φ q) = 1 := by omega
    have hphi_lt : (φ q).val + 1 < T.spine.card := by
      let i1 : Fin S.spine.card := ⟨q.val + 1, hlt⟩
      have hltφ : φ q < φ i1 := hφ (by change q.val < q.val + 1; omega)
      have hv : (φ q).val < (φ i1).val := hltφ
      have hilt := (φ i1).isLt
      omega
    exact T.sideLeaf_mem_children hsT hfT (φ q) hphi_lt hbT
  · let CS := S.children (S.spineAt q)
    let CT := T.children (T.spineAt (φ q))
    have hcard : CS.card ≤ CT.card := by
      have h1 := S.children_card_eq_one_add_wordBit q
      have h2 := T.children_card_eq_one_add_wordBit (φ q)
      have hb := hbit q
      dsimp [CS, CT]
      omega
    exact (headMap CS CT hcard ⟨u, hqchild⟩).property


theorem wordMap_nonlast_sideLeaf (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hnS : 2 ≤ S.n)
    (φ : Fin S.spine.card → Fin T.spine.card)
    (hφ : StrictMono φ)
    (hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i))
    {u : Fin S.n} (hu : u ∉ S.spine) (hu0 : u ≠ S.root)
    (hlt : (S.spineIndex (S.parent u) (S.parent_mem_spine u hu0)).val + 1 < S.spine.card) :
    ∃ (hltT : (φ (S.spineIndex (S.parent u) (S.parent_mem_spine u hu0))).val + 1 < T.spine.card)
      (hbT : T.wordBit (φ (S.spineIndex (S.parent u) (S.parent_mem_spine u hu0))) = 1),
      wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u =
        T.sideLeaf hsT hfT (φ (S.spineIndex (S.parent u) (S.parent_mem_spine u hu0))) hltT hbT := by
  classical
  let q : Fin S.spine.card := S.spineIndex (S.parent u) (S.parent_mem_spine u hu0)
  have hltq : q.val + 1 < S.spine.card := by simpa [q] using hlt
  have hqsp : S.spineAt q = S.parent u := by
    dsimp [q]; exact S.spineAt_spineIndex _ _
  have hqchild : u ∈ S.children (S.spineAt q) := by
    rw [hqsp]; exact (S.mem_children u (S.parent u)).mpr ⟨hu0, rfl⟩
  have hmainne : u ≠ S.spineAt ⟨q.val + 1, hltq⟩ := by
    intro he; apply hu; rw [he]; exact S.mem_spineAt _
  have hmainmem : S.spineAt ⟨q.val + 1, hltq⟩ ∈ S.children (S.spineAt q) :=
    S.next_spine_mem_children hfS q hltq
  have hcard2 : 2 ≤ (S.children (S.spineAt q)).card := by
    have hsub : ({u, S.spineAt ⟨q.val + 1, hltq⟩} : Finset (Fin S.n)) ⊆
        S.children (S.spineAt q) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hqchild
      · exact hmainmem
    have hc := Finset.card_le_card hsub
    have hpair : ({u, S.spineAt ⟨q.val + 1, hltq⟩} : Finset (Fin S.n)).card = 2 := by
      have hnot : u ∉ ({S.spineAt ⟨q.val + 1, hltq⟩} : Finset (Fin S.n)) := by
        simp [hmainne]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
    omega
  have hle2 := S.children_card_le_two hsS (S.spineAt q)
  have hbS : S.wordBit q = 1 := by
    have hc := S.children_card_eq_one_add_wordBit q
    unfold wordBit at hc ⊢
    omega
  have hbT0 := T.wordBit_zero_or_one hsT (φ q)
  have hbitq := hbit q
  have hbT : T.wordBit (φ q) = 1 := by omega
  have hphi_lt : (φ q).val + 1 < T.spine.card := by
    let i1 : Fin S.spine.card := ⟨q.val + 1, hltq⟩
    have hltφ : φ q < φ i1 := hφ (by change q.val < q.val + 1; omega)
    have hv : (φ q).val < (φ i1).val := hltφ
    have hilt := (φ i1).isLt
    omega
  unfold wordMap
  rw [dif_neg hu]
  dsimp only
  set q' : Fin S.spine.card := S.spineIndex (S.parent u) (S.parent_mem_spine u hu0)
  have hq' : q' = q := by dsimp [q', q]
  have hcond : q'.val + 1 < S.spine.card := by simpa [hq'] using hltq
  split_ifs with hlt'
  · refine ⟨?_, ?_, ?_⟩
    · simpa [hq'] using hphi_lt
    · simpa [hq'] using hbT
    · rfl
  · exact False.elim (hlt' hcond)

theorem wordMap_last_headMap (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hnS : 2 ≤ S.n)
    (φ : Fin S.spine.card → Fin T.spine.card)
    (hφ : StrictMono φ)
    (hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i))
    {u : Fin S.n} (hu : u ∉ S.spine) (hu0 : u ≠ S.root)
    (q : Fin S.spine.card)
    (hqdef : q = S.spineIndex (S.parent u) (S.parent_mem_spine u hu0))
    (hlast : ¬ (q.val + 1 < S.spine.card)) :
    ∃ (huChild : u ∈ S.children (S.spineAt q))
      (hcard : (S.children (S.spineAt q)).card ≤
        (T.children (T.spineAt (φ q))).card),
      wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u =
        (headMap (S.children (S.spineAt q))
          (T.children (T.spineAt (φ q))) hcard ⟨u, huChild⟩).val := by
  classical
  have hqsp : S.spineAt q = S.parent u := by
    rw [hqdef]; exact S.spineAt_spineIndex _ _
  have huChild : u ∈ S.children (S.spineAt q) := by
    rw [hqsp]; exact (S.mem_children u (S.parent u)).mpr ⟨hu0, rfl⟩
  have hcard : (S.children (S.spineAt q)).card ≤
      (T.children (T.spineAt (φ q))).card := by
    have h1 := S.children_card_eq_one_add_wordBit q
    have h2 := T.children_card_eq_one_add_wordBit (φ q)
    have hb := hbit q
    omega
  unfold wordMap
  rw [dif_neg hu]
  dsimp only
  set q' : Fin S.spine.card := S.spineIndex (S.parent u) (S.parent_mem_spine u hu0)
  have hq' : q' = q := hqdef.symm
  have hlast' : ¬ (q'.val + 1 < S.spine.card) := by simpa [hq'] using hlast
  split_ifs with hlt
  · exact False.elim (hlast' hlt)
  · refine ⟨?_, ?_, ?_⟩
    · simpa [hq'] using huChild
    · simpa [hq'] using hcard
    · -- expression equality
      have hqeq : q = q' := hqdef
      subst q
      rfl


theorem leaf_eq_of_ancestor {T : RootedTree} {x y : Fin T.n}
    (hx : T.Leaf x) (hxy : Ancestor T x y) : y = x := hx y hxy

theorem child_parent_eq {T : RootedTree} {u w : Fin T.n}
    (h : u ∈ T.children w) : T.parent u = w := ((T.mem_children u w).mp h).2

theorem child_ne_root {T : RootedTree} {u w : Fin T.n}
    (h : u ∈ T.children w) : u ≠ T.root := ((T.mem_children u w).mp h).1

theorem child_spineAt_eq_succ (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T) (hn : 2 ≤ T.n)
    {j k : Fin T.spine.card}
    (hchild : T.spineAt k ∈ T.children (T.spineAt j)) :
    k.val = j.val + 1 := by
  classical
  have hkroot : T.spineAt k ≠ T.root := T.child_ne_root hchild
  have hkpos : k.val ≠ 0 := by
    intro h0
    apply hkroot
    have hcardpos : 0 < T.spine.card := by have := k.isLt; omega
    have hk0 : k = ⟨0, hcardpos⟩ := Fin.ext h0
    rw [hk0]
    exact T.spineAt_root_of_two_le hn
  let i : Fin T.spine.card := ⟨k.val - 1, by have := k.isLt; omega⟩
  have hik : (⟨i.val + 1, by have := k.isLt; change i.val + 1 < T.spine.card; dsimp [i]; omega⟩ : Fin T.spine.card) = k := by
    apply Fin.ext
    dsimp [i]
    omega
  have hpar := T.spineAt_succ_parent hf i (by
    have := k.isLt
    change i.val + 1 < T.spine.card
    dsimp [i]
    omega)
  rw [hik] at hpar
  have hpar' : T.parent (T.spineAt k) = T.spineAt j := T.child_parent_eq hchild
  have hkj : T.spineAt i = T.spineAt j := hpar.symm.trans hpar'
  have hiq : i = j := spineAt_injective T hkj
  have hv := congrArg Fin.val hiq
  dsimp [i] at hv
  omega

theorem comb_child_eq_of_ne_main (S : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree S)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree S)
    {q : Fin S.spine.card} (hlt : q.val + 1 < S.spine.card)
    {u v : Fin S.n}
    (hu : u ∈ S.children (S.spineAt q))
    (hu' : u ≠ S.spineAt ⟨q.val + 1, hlt⟩)
    (hv : v ∈ S.children (S.spineAt q))
    (hv' : v ≠ S.spineAt ⟨q.val + 1, hlt⟩) : u = v := by
  classical
  have hmainmem : S.spineAt ⟨q.val + 1, hlt⟩ ∈ S.children (S.spineAt q) :=
    S.next_spine_mem_children hf q hlt
  have hcard2 : 2 ≤ (S.children (S.spineAt q)).card := by
    have hsub : ({u, S.spineAt ⟨q.val + 1, hlt⟩} : Finset (Fin S.n)) ⊆
        S.children (S.spineAt q) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hmainmem
    have hc := Finset.card_le_card hsub
    have hpair : ({u, S.spineAt ⟨q.val + 1, hlt⟩} : Finset (Fin S.n)).card = 2 := by
      have hnot : u ∉ ({S.spineAt ⟨q.val + 1, hlt⟩} : Finset (Fin S.n)) := by
        simp [hu']
      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
    omega
  have hle2 := S.children_card_le_two hs (S.spineAt q)
  have hbS : S.wordBit q = 1 := by
    have hc := S.children_card_eq_one_add_wordBit q
    unfold wordBit at hc ⊢
    omega
  have huSide := S.sideLeaf_unique hs hf q hlt hbS hu hu'
  have hvSide := S.sideLeaf_unique hs hf q hlt hbS hv hv'
  exact huSide.trans hvSide.symm


theorem wordMap_injective (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hnS : 2 ≤ S.n) (hnT : 2 ≤ T.n)
    (φ : Fin S.spine.card → Fin T.spine.card)
    (hφ : StrictMono φ)
    (hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i)) :
    Function.Injective (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit) := by
  classical
  intro u v hf
  have hu0of : ∀ {z : Fin S.n}, z ∉ S.spine → z ≠ S.root := by
    intro z hz hroot
    apply hz
    rw [hroot]
    exact S.root_mem_spine_of_two_le hnS
  by_cases hu : u ∈ S.spine
  · by_cases hv : v ∈ S.spine
    · -- both on the spine
      have hfu := wordMap_spine S T hsS hfS hsT hfT hnS φ hφ hbit hu
      have hfv := wordMap_spine S T hsS hfS hsT hfT hnS φ hφ hbit hv
      rw [hfu, hfv] at hf
      have hlin : S.spineIndex u hu = S.spineIndex v hv :=
        hφ.injective (spineAt_injective T hf)
      calc
        u = S.spineAt (S.spineIndex u hu) := (S.spineAt_spineIndex u hu).symm
        _ = S.spineAt (S.spineIndex v hv) := by rw [hlin]
        _ = v := S.spineAt_spineIndex v hv
    · -- u spine, v non-spine
      have hv0 := hu0of hv
      let qv : Fin S.spine.card := S.spineIndex (S.parent v) (S.parent_mem_spine v hv0)
      have hqvsp : S.spineAt qv = S.parent v := by
        dsimp [qv]; exact S.spineAt_spineIndex _ _
      have hmemv : wordMap S T hsS hfS hsT hfT hnS φ hφ hbit v ∈
          T.children (T.spineAt (φ qv)) := by
        simpa [qv] using
          (wordMap_not_spine_mem_children S T hsS hfS hsT hfT hnS φ hφ hbit hv hv0)
      have hfusp := wordMap_spine S T hsS hfS hsT hfT hnS φ hφ hbit hu
      by_cases hltv : qv.val + 1 < S.spine.card
      · -- v maps to a side leaf
        obtain ⟨hltT, hbT, hveq⟩ :=
          wordMap_nonlast_sideLeaf S T hsS hfS hsT hfT hnS φ hφ hbit hv hv0 (by simpa [qv] using hltv)
        have hleaf : T.Leaf (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit v) := by
          rw [hveq]
          exact T.sideLeaf_leaf hsT hfT (φ qv) hltT hbT
        have hnotleaf : ¬ T.Leaf (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u) := by
          rw [hfusp]
          intro hl
          have hint : T.Internal (T.spineAt (φ (S.spineIndex u hu))) :=
            (T.mem_spine _).mp (T.mem_spineAt _)
          exact (T.internal_iff_not_leaf _).mp hint hl
        exact False.elim (hnotleaf (by rw [hf]; exact hleaf))
      · -- v's parent is the last spine vertex
        have hlastEq : qv.val + 1 = S.spine.card := by
          have := qv.isLt; omega
        let iu : Fin S.spine.card := S.spineIndex u hu
        have hiu_le : iu ≤ qv := by
          change iu.val ≤ qv.val
          have := iu.isLt
          omega
        have hphi_le : (φ iu).val ≤ (φ qv).val := hφ.monotone hiu_le
        have hfchild : wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u ∈
            T.children (T.spineAt (φ qv)) := by
          rw [hf]; exact hmemv
        rw [show wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u =
            T.spineAt (φ iu) from hfusp] at hfchild
        have hsucc := child_spineAt_eq_succ T hfT hnT hfchild
        change (φ iu).val = (φ qv).val + 1 at hsucc
        omega
  · by_cases hv : v ∈ S.spine
    · -- symmetric: u non-spine, v spine
      -- apply the previous case with u,v swapped
      have hu0 := hu0of hu
      let qu : Fin S.spine.card := S.spineIndex (S.parent u) (S.parent_mem_spine u hu0)
      have hqusp : S.spineAt qu = S.parent u := by
        dsimp [qu]; exact S.spineAt_spineIndex _ _
      have hmemu : wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u ∈
          T.children (T.spineAt (φ qu)) := by
        simpa [qu] using
          (wordMap_not_spine_mem_children S T hsS hfS hsT hfT hnS φ hφ hbit hu hu0)
      have hfvsp := wordMap_spine S T hsS hfS hsT hfT hnS φ hφ hbit hv
      by_cases hltu : qu.val + 1 < S.spine.card
      · obtain ⟨hltT, hbT, hueq⟩ :=
          wordMap_nonlast_sideLeaf S T hsS hfS hsT hfT hnS φ hφ hbit hu hu0 (by simpa [qu] using hltu)
        have hleaf : T.Leaf (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u) := by
          rw [hueq]
          exact T.sideLeaf_leaf hsT hfT (φ qu) hltT hbT
        have hnotleaf : ¬ T.Leaf (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit v) := by
          rw [hfvsp]
          intro hl
          have hint : T.Internal (T.spineAt (φ (S.spineIndex v hv))) :=
            (T.mem_spine _).mp (T.mem_spineAt _)
          exact (T.internal_iff_not_leaf _).mp hint hl
        exact False.elim (hnotleaf (by rw [← hf]; exact hleaf))
      · have hlastEq : qu.val + 1 = S.spine.card := by
          have := qu.isLt; omega
        let iv : Fin S.spine.card := S.spineIndex v hv
        have hiv_le : iv ≤ qu := by
          change iv.val ≤ qu.val
          have := iv.isLt
          omega
        have hphi_le : (φ iv).val ≤ (φ qu).val := hφ.monotone hiv_le
        have hfchild : wordMap S T hsS hfS hsT hfT hnS φ hφ hbit v ∈
            T.children (T.spineAt (φ qu)) := by
          rw [← hf]; exact hmemu
        rw [show wordMap S T hsS hfS hsT hfT hnS φ hφ hbit v =
            T.spineAt (φ iv) from hfvsp] at hfchild
        have hsucc := child_spineAt_eq_succ T hfT hnT hfchild
        change (φ iv).val = (φ qu).val + 1 at hsucc
        omega
    · -- both off the spine
      have hu0 := hu0of hu
      have hv0 := hu0of hv
      let qu : Fin S.spine.card := S.spineIndex (S.parent u) (S.parent_mem_spine u hu0)
      let qv : Fin S.spine.card := S.spineIndex (S.parent v) (S.parent_mem_spine v hv0)
      have hqusp : S.spineAt qu = S.parent u := by
        dsimp [qu]; exact S.spineAt_spineIndex _ _
      have hqvsp : S.spineAt qv = S.parent v := by
        dsimp [qv]; exact S.spineAt_spineIndex _ _
      have huchild : u ∈ S.children (S.spineAt qu) := by
        rw [hqusp]; exact (S.mem_children u (S.parent u)).mpr ⟨hu0, rfl⟩
      have hvchild : v ∈ S.children (S.spineAt qv) := by
        rw [hqvsp]; exact (S.mem_children v (S.parent v)).mpr ⟨hv0, rfl⟩
      have hmemu : wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u ∈
          T.children (T.spineAt (φ qu)) := by
        simpa [qu] using
          (wordMap_not_spine_mem_children S T hsS hfS hsT hfT hnS φ hφ hbit hu hu0)
      have hmemv : wordMap S T hsS hfS hsT hfT hnS φ hφ hbit v ∈
          T.children (T.spineAt (φ qv)) := by
        simpa [qv] using
          (wordMap_not_spine_mem_children S T hsS hfS hsT hfT hnS φ hφ hbit hv hv0)
      by_cases hqeq : qu = qv
      · -- same parent spine vertex
        have hvchild_qu : v ∈ S.children (S.spineAt qu) := by
          rw [hqeq]
          exact hvchild
        by_cases hlt : qu.val + 1 < S.spine.card
        · have hu' : u ≠ S.spineAt ⟨qu.val + 1, hlt⟩ := by
            intro he; apply hu; rw [he]; exact S.mem_spineAt _
          have hv' : v ≠ S.spineAt ⟨qu.val + 1, hlt⟩ := by
            intro he; apply hv; rw [he]; exact S.mem_spineAt _
          exact S.comb_child_eq_of_ne_main hsS hfS hlt huchild hu' hvchild_qu hv'
        · -- last spine vertex: use headMap rank equality
          have hqdef_u : qu = S.spineIndex (S.parent u) (S.parent_mem_spine u hu0) := by
            dsimp [qu]
          have hqdef_v : qu = S.spineIndex (S.parent v) (S.parent_mem_spine v hv0) := by
            refine hqeq.trans ?_
            dsimp [qv]
          obtain ⟨huChild, hcardu, hfu⟩ :=
            wordMap_last_headMap S T hsS hfS hsT hfT hnS φ hφ hbit hu hu0 qu hqdef_u hlt
          obtain ⟨hvChild, hcardv, hfv⟩ :=
            wordMap_last_headMap S T hsS hfS hsT hfT hnS φ hφ hbit hv hv0 qu hqdef_v hlt
          let CS := S.children (S.spineAt qu)
          let CT := T.children (T.spineAt (φ qu))
          let xu : ↥CT := headMap CS CT hcardu ⟨u, huChild⟩
          let xv : ↥CT := headMap CS CT hcardv ⟨v, hvChild⟩
          have hxu_val : (xu : Fin T.n) = wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u := hfu.symm
          have hxv_val : (xv : Fin T.n) = wordMap S T hsS hfS hsT hfT hnS φ hφ hbit v := hfv.symm
          have hxsub : xu = xv := Subtype.ext (by
            have := congrArg id hf
            rw [← hxu_val, ← hxv_val] at this
            exact this)
          have hrank_u : rankIn CT xu.val xu.property = rankIn CS u huChild :=
            headMap_rank CS CT hcardu ⟨u, huChild⟩
          have hrank_v : rankIn CT xv.val xv.property = rankIn CS v hvChild :=
            headMap_rank CS CT hcardv ⟨v, hvChild⟩
          have hrankCT : rankIn CT xu.val xu.property = rankIn CT xv.val xv.property :=
            congrArg (fun z : ↥CT => rankIn CT z.val z.property) hxsub
          have hrank_eq : rankIn CS u huChild = rankIn CS v hvChild := by
            calc
              rankIn CS u huChild = rankIn CT xu.val xu.property := hrank_u.symm
              _ = rankIn CT xv.val xv.property := hrankCT
              _ = rankIn CS v hvChild := hrank_v
          have hle1 : u.val ≤ v.val := (rankIn_le_iff CS u v huChild hvChild).mp (le_of_eq hrank_eq)
          have hle2 : v.val ≤ u.val := (rankIn_le_iff CS v u hvChild huChild).mp (le_of_eq hrank_eq.symm)
          exact Fin.ext (Nat.le_antisymm hle1 hle2)
      · -- different parent spine vertices
        have hpar_eq : T.parent (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit u) =
            T.parent (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit v) := by rw [hf]
        rw [T.child_parent_eq hmemu, T.child_parent_eq hmemv] at hpar_eq
        have hphi_eq : φ qu = φ qv := spineAt_injective T hpar_eq
        exact False.elim (hqeq (hφ.injective hphi_eq))


theorem sideLeaf_lca_later (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (a : Fin T.spine.card) (ha : a.val + 1 < T.spine.card)
    (hb : T.wordBit a = 1)
    {b : Fin T.spine.card} (hab : a < b)
    {Y : Fin T.n} (hY : Y = T.spineAt b ∨ Y ∈ T.children (T.spineAt b)) :
    IsLCA T (T.spineAt a) (T.sideLeaf hs hf a ha hb) Y := by
  classical
  let s := T.sideLeaf hs hf a ha hb
  have hsch := T.sideLeaf_mem_children hs hf a ha hb
  have hspar : T.parent s = T.spineAt a := T.child_parent_eq hsch
  have hsleaf : T.Leaf s := T.sideLeaf_leaf hs hf a ha hb
  have hanc_a_s : Ancestor T (T.spineAt a) s := by
    rw [← hspar]; exact T.parent_ancestor s
  have hanc_a_Y : Ancestor T (T.spineAt a) Y := by
    rcases hY with rfl | hYc
    · exact (T.spineAt_ancestor_iff hf a b).mpr (le_of_lt hab)
    · exact T.ancestor_trans ((T.spineAt_ancestor_iff hf a b).mpr (le_of_lt hab))
        (T.children_spineAt_subset_ancestors b hYc)
  have hne_s_Y : s ≠ Y := by
    rcases hY with rfl | hYc
    · intro heq
      have hint : T.Internal (T.spineAt b) := (T.mem_spine _).mp (T.mem_spineAt b)
      have hnotleaf : ¬ T.Leaf (T.spineAt b) := (T.internal_iff_not_leaf _).mp hint
      apply hnotleaf
      rw [← heq]
      exact hsleaf
    · intro heq
      have hp := congrArg T.parent heq
      rw [hspar, T.child_parent_eq hYc] at hp
      have hab_eq := spineAt_injective T hp
      exact (ne_of_lt hab) hab_eq
  refine ⟨hanc_a_s, hanc_a_Y, ?_⟩
  intro q hq_s hq_Y
  by_cases hqs : q = s
  · subst q
    exact False.elim (hne_s_Y (by
      have hy : Y = s := hsleaf Y hq_Y
      exact hy.symm))
  · have hq_parent : Ancestor T q (T.spineAt a) := by
      have hp := T.ancestor_to_parent hq_s hqs
      rw [hspar] at hp
      exact hp
    exact hq_parent

theorem wordMap_ancestor (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hnS : 2 ≤ S.n)
    (φ : Fin S.spine.card → Fin T.spine.card)
    (hφ : StrictMono φ)
    (hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i))
    {x y : Fin S.n} (hxy : Ancestor S x y) :
    Ancestor T (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit x)
      (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit y) := by
  classical
  have hroot : ∀ {z : Fin S.n}, z ∉ S.spine → z ≠ S.root := by
    intro z hz hroot
    apply hz; rw [hroot]; exact S.root_mem_spine_of_two_le hnS
  by_cases hx : x ∈ S.spine
  · let i : Fin S.spine.card := S.spineIndex x hx
    have hix : S.spineAt i = x := S.spineAt_spineIndex x hx
    have hfxi : wordMap S T hsS hfS hsT hfT hnS φ hφ hbit x =
        T.spineAt (φ i) := by
      rw [← hix]
      simpa only [S.spineIndex_spineAt i] using
        wordMap_spine S T hsS hfS hsT hfT hnS φ hφ hbit (S.mem_spineAt i)
    rw [hfxi]
    have hxy' : Ancestor S (S.spineAt i) y := by rwa [hix]
    by_cases hy : y ∈ S.spine
    · let j : Fin S.spine.card := S.spineIndex y hy
      have hjy : S.spineAt j = y := S.spineAt_spineIndex y hy
      have hfyj : wordMap S T hsS hfS hsT hfT hnS φ hφ hbit y =
          T.spineAt (φ j) := by
        rw [← hjy]
        simpa only [S.spineIndex_spineAt j] using
          wordMap_spine S T hsS hfS hsT hfT hnS φ hφ hbit (S.mem_spineAt j)
      rw [hfyj]
      have hanc' : Ancestor S (S.spineAt i) (S.spineAt j) := by rwa [hjy]
      have hij : i ≤ j := (S.spineAt_ancestor_iff hfS i j).mp hanc'
      exact (T.spineAt_ancestor_iff hfT (φ i) (φ j)).mpr (hφ.monotone hij)
    · have hy0 := hroot hy
      let q : Fin S.spine.card := S.spineIndex (S.parent y) (S.parent_mem_spine y hy0)
      have hqsp : S.spineAt q = S.parent y := by
        dsimp [q]; exact S.spineAt_spineIndex _ _
      have hij : i ≤ q := (S.spineAt_ancestor_nonSpine_iff hfS hnS hy hqsp.symm i).mp hxy'
      have hanc0 : Ancestor T (T.spineAt (φ i)) (T.spineAt (φ q)) :=
        (T.spineAt_ancestor_iff hfT (φ i) (φ q)).mpr (hφ.monotone hij)
      have hydesc : Ancestor T (T.spineAt (φ q))
          (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit y) := by
        have hm := wordMap_not_spine_mem_children S T hsS hfS hsT hfT hnS φ hφ hbit hy hy0
        exact T.children_spineAt_subset_ancestors (φ q) (by simpa [q] using hm)
      exact T.ancestor_trans hanc0 hydesc
  · have hx0 := hroot hx
    have hxleaf : S.Leaf x := (S.off_spine hx hx0).1
    have hyx : y = x := hxleaf y hxy
    rw [hyx]
    exact T.ancestor_refl _


theorem lca_leaf_spine (S : RootedTree)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hnS : 2 ≤ S.n)
    {x y : Fin S.n} (hx : x ∉ S.spine) (hy : y ∈ S.spine)
    {qx iy : Fin S.spine.card}
    (hqx : S.spineAt qx = S.parent x) (hiy : S.spineAt iy = y)
    (hlt : qx < iy) : IsLCA S (S.spineAt qx) x y := by
  classical
  have hx0 : x ≠ S.root := by
    intro hroot; apply hx; rw [hroot]; exact S.root_mem_spine_of_two_le hnS
  have hxleaf : S.Leaf x := (S.off_spine hx hx0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hqx]; exact S.parent_ancestor x
  · rw [← hiy]
    exact (S.spineAt_ancestor_iff hfS qx iy).mpr (le_of_lt hlt)
  · intro q hq_x hq_y
    by_cases hqeq : q = x
    · subst q
      exfalso
      have hyx : y = x := hxleaf y hq_y
      apply hx
      rw [← hyx, ← hiy]
      exact S.mem_spineAt iy
    · have hp := S.ancestor_to_parent hq_x hqeq
      rw [← hqx] at hp
      exact hp

theorem lca_leaf_leaf (S : RootedTree)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hnS : 2 ≤ S.n)
    {x y : Fin S.n} (hx : x ∉ S.spine) (hy : y ∉ S.spine)
    {qx qy : Fin S.spine.card}
    (hqx : S.spineAt qx = S.parent x) (hqy : S.spineAt qy = S.parent y)
    (hlt : qx < qy) : IsLCA S (S.spineAt qx) x y := by
  classical
  have hx0 : x ≠ S.root := by
    intro hroot; apply hx; rw [hroot]; exact S.root_mem_spine_of_two_le hnS
  have hxleaf : S.Leaf x := (S.off_spine hx hx0).1
  have hanc_y_step : Ancestor S (S.spineAt qy) y := by
    rw [hqy]; exact S.parent_ancestor y
  refine ⟨?_, ?_, ?_⟩
  · rw [hqx]; exact S.parent_ancestor x
  · exact S.ancestor_trans ((S.spineAt_ancestor_iff hfS qx qy).mpr (le_of_lt hlt)) hanc_y_step
  · intro q hq_x hq_y
    by_cases hqeq : q = x
    · subst q
      have hyx : y = x := hxleaf y hq_y
      have hp : S.parent x = S.parent y := by rw [hyx]
      rw [← hqx, ← hqy] at hp
      have hqq : qx = qy := spineAt_injective S hp
      exact False.elim ((ne_of_lt hlt) hqq)
    · have hp := S.ancestor_to_parent hq_x hqeq
      rw [← hqx] at hp
      exact hp


theorem wordMap_spineAt_index (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hnS : 2 ≤ S.n)
    (φ : Fin S.spine.card → Fin T.spine.card)
    (hφ : StrictMono φ)
    (hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i))
    (q : Fin S.spine.card) :
    wordMap S T hsS hfS hsT hfT hnS φ hφ hbit (S.spineAt q) =
      T.spineAt (φ q) := by
  simpa only [S.spineIndex_spineAt q] using
    wordMap_spine S T hsS hfS hsT hfT hnS φ hφ hbit (S.mem_spineAt q)

theorem wordMap_lca_incomp (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hnS : 2 ≤ S.n) (hnT : 2 ≤ T.n)
    (φ : Fin S.spine.card → Fin T.spine.card)
    (hφ : StrictMono φ)
    (hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i))
    {w x y : Fin S.n} (hw : IsLCA S w x y) (hin : S.Incomp x y) :
    IsLCA T (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit w)
      (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit x)
      (wordMap S T hsS hfS hsT hfT hnS φ hφ hbit y) := by
  classical
  let f := wordMap S T hsS hfS hsT hfT hnS φ hφ hbit
  have hroot : ∀ {z : Fin S.n}, z ∉ S.spine → z ≠ S.root := by
    intro z hz hroot
    apply hz; rw [hroot]; exact S.root_mem_spine_of_two_le hnS
  have hin_ne : x ≠ y := incomp_ne hin
  change IsLCA T (f w) (f x) (f y)
  have hf_spine : ∀ {z : Fin S.n} (hz : z ∈ S.spine) (iz : Fin S.spine.card),
      S.spineAt iz = z → f z = T.spineAt (φ iz) := by
    intro z hz iz hiz
    dsimp [f]
    rw [← hiz]
    exact wordMap_spineAt_index S T hsS hfS hsT hfT hnS φ hφ hbit iz
  have hf_side : ∀ {z : Fin S.n} (hz : z ∉ S.spine)
      (qz : Fin S.spine.card), S.spineAt qz = S.parent z →
      (qz.val + 1 < S.spine.card) →
      ∃ (hltT : (φ qz).val + 1 < T.spine.card)
        (hbT : T.wordBit (φ qz) = 1),
        f z = T.sideLeaf hsT hfT (φ qz) hltT hbT := by
    intro z hz qz hqz hlt
    have hz0 := hroot hz
    have hqzdef' : qz = S.spineIndex (S.parent z) (S.parent_mem_spine z hz0) := by
      apply spineAt_injective S
      rw [hqz, S.spineAt_spineIndex _ _]
    have hlt' : (S.spineIndex (S.parent z) (S.parent_mem_spine z hz0)).val + 1 < S.spine.card := by
      simpa [hqzdef'] using hlt
    obtain ⟨hltT, hbT, heq⟩ :=
      wordMap_nonlast_sideLeaf S T hsS hfS hsT hfT hnS φ hφ hbit hz hz0 hlt'
    refine ⟨?_, ?_, ?_⟩
    · simpa [hqzdef'] using hltT
    · simpa [hqzdef'] using hbT
    · simpa [hqzdef', f] using heq
  by_cases hx : x ∈ S.spine <;> by_cases hy : y ∈ S.spine
  · -- both spine: comparable
    exfalso
    let ix : Fin S.spine.card := S.spineIndex x hx
    let iy : Fin S.spine.card := S.spineIndex y hy
    have hix : S.spineAt ix = x := S.spineAt_spineIndex x hx
    have hiy : S.spineAt iy = y := S.spineAt_spineIndex y hy
    rcases le_total ix iy with hle | hle
    · exact hin.1 (by
        rw [← hix, ← hiy]
        exact (S.spineAt_ancestor_iff hfS ix iy).mpr hle)
    · exact hin.2 (by
        rw [← hix, ← hiy]
        exact (S.spineAt_ancestor_iff hfS iy ix).mpr hle)
  · -- x spine, y non-spine
    have hy0 := hroot hy
    let ix : Fin S.spine.card := S.spineIndex x hx
    have hix : S.spineAt ix = x := S.spineAt_spineIndex x hx
    let qy : Fin S.spine.card := S.spineIndex (S.parent y) (S.parent_mem_spine y hy0)
    have hqy : S.spineAt qy = S.parent y := by
      dsimp [qy]; exact S.spineAt_spineIndex _ _
    have hnot : ¬ ix ≤ qy := by
      intro hle
      apply hin.1
      rw [← hix]
      exact (S.spineAt_ancestor_nonSpine_iff hfS hnS hy hqy.symm ix).mpr hle
    have hqy_lt : qy < ix := lt_of_not_ge hnot
    have hltq : qy.val + 1 < S.spine.card := by
      have := Fin.lt_def.mp hqy_lt
      have := ix.isLt
      omega
    have hLsrc : IsLCA S (S.spineAt qy) y x :=
      lca_leaf_spine S hfS hnS hy hx hqy hix hqy_lt
    have hwq : w = S.spineAt qy := S.lca_unique hw (lca_symm hLsrc)
    have hfw : f w = T.spineAt (φ qy) := by
      have hwsp : w ∈ S.spine := by rw [hwq]; exact S.mem_spineAt qy
      exact hf_spine hwsp qy hwq.symm
    have hfx : f x = T.spineAt (φ ix) := hf_spine hx ix hix
    obtain ⟨hltT, hbT, hyeq⟩ := hf_side hy qy hqy hltq
    have hφlt : φ qy < φ ix := hφ hqy_lt
    have hLt0 := sideLeaf_lca_later T hsT hfT (φ qy) hltT hbT hφlt
      (Y := f x) (Or.inl hfx)
    have hLt := lca_symm hLt0
    rw [hfx] at hLt
    rw [hfw, hfx, hyeq]
    exact hLt
  · -- x non-spine, y spine
    have hx0 := hroot hx
    let iy : Fin S.spine.card := S.spineIndex y hy
    have hiy : S.spineAt iy = y := S.spineAt_spineIndex y hy
    let qx : Fin S.spine.card := S.spineIndex (S.parent x) (S.parent_mem_spine x hx0)
    have hqx : S.spineAt qx = S.parent x := by
      dsimp [qx]; exact S.spineAt_spineIndex _ _
    have hnot : ¬ iy ≤ qx := by
      intro hle
      apply hin.2
      rw [← hiy]
      exact (S.spineAt_ancestor_nonSpine_iff hfS hnS hx hqx.symm iy).mpr hle
    have hqx_lt : qx < iy := lt_of_not_ge hnot
    have hltq : qx.val + 1 < S.spine.card := by
      have := Fin.lt_def.mp hqx_lt
      have := iy.isLt
      omega
    have hLsrc : IsLCA S (S.spineAt qx) x y :=
      lca_leaf_spine S hfS hnS hx hy hqx hiy hqx_lt
    have hwq : w = S.spineAt qx := S.lca_unique hw hLsrc
    have hfw : f w = T.spineAt (φ qx) := by
      have hwsp : w ∈ S.spine := by rw [hwq]; exact S.mem_spineAt qx
      exact hf_spine hwsp qx hwq.symm
    have hfy : f y = T.spineAt (φ iy) := hf_spine hy iy hiy
    obtain ⟨hltT, hbT, hxeq⟩ := hf_side hx qx hqx hltq
    have hφlt : φ qx < φ iy := hφ hqx_lt
    have hLt := sideLeaf_lca_later T hsT hfT (φ qx) hltT hbT hφlt
      (Y := f y) (Or.inl hfy)
    rw [hfw, hxeq]
    exact hLt
  · -- both non-spine
    have hx0 := hroot hx
    have hy0 := hroot hy
    let qx : Fin S.spine.card := S.spineIndex (S.parent x) (S.parent_mem_spine x hx0)
    let qy : Fin S.spine.card := S.spineIndex (S.parent y) (S.parent_mem_spine y hy0)
    have hqx : S.spineAt qx = S.parent x := by
      dsimp [qx]; exact S.spineAt_spineIndex _ _
    have hqy : S.spineAt qy = S.parent y := by
      dsimp [qy]; exact S.spineAt_spineIndex _ _
    have hfxmem : f x ∈ T.children (T.spineAt (φ qx)) := by
      dsimp [f]
      simpa [qx] using
        (wordMap_not_spine_mem_children S T hsS hfS hsT hfT hnS φ hφ hbit hx hx0)
    have hfymem : f y ∈ T.children (T.spineAt (φ qy)) := by
      dsimp [f]
      simpa [qy] using
        (wordMap_not_spine_mem_children S T hsS hfS hsT hfT hnS φ hφ hbit hy hy0)
    rcases lt_trichotomy qx qy with hlt | heq | hgt
    · -- qx < qy
      have hltq : qx.val + 1 < S.spine.card := by
        have := Fin.lt_def.mp hlt
        have := qy.isLt
        omega
      have hLsrc : IsLCA S (S.spineAt qx) x y :=
        lca_leaf_leaf S hfS hnS hx hy hqx hqy hlt
      have hwq : w = S.spineAt qx := S.lca_unique hw hLsrc
      have hfw : f w = T.spineAt (φ qx) := by
        have hwsp : w ∈ S.spine := by rw [hwq]; exact S.mem_spineAt qx
        exact hf_spine hwsp qx hwq.symm
      obtain ⟨hltT, hbT, hxeq⟩ := hf_side hx qx hqx hltq
      have hφlt : φ qx < φ qy := hφ hlt
      have hLt := sideLeaf_lca_later T hsT hfT (φ qx) hltT hbT hφlt
        (Y := f y) (Or.inr hfymem)
      rw [hfw, hxeq]
      exact hLt
    · -- same parent
      have hqeq : qx = qy := heq
      have hparent : S.parent x = S.parent y := by rw [← hqx, ← hqy, hqeq]
      have hLsrc : IsLCA S (S.spineAt qx) x y := by
        rw [hqx]
        exact S.siblings_lca hparent hin_ne
      have hwq : w = S.spineAt qx := S.lca_unique hw hLsrc
      have hfw : f w = T.spineAt (φ qx) := by
        have hwsp : w ∈ S.spine := by rw [hwq]; exact S.mem_spineAt qx
        exact hf_spine hwsp qx hwq.symm
      have hfymem' : f y ∈ T.children (T.spineAt (φ qx)) := by
        simpa [qy, hqeq] using hfymem
      have hparT : T.parent (f x) = T.parent (f y) := by
        rw [T.child_parent_eq hfxmem, T.child_parent_eq hfymem']
      have hfxyn : f x ≠ f y := by
        intro heq'
        exact hin_ne (wordMap_injective S T hsS hfS hsT hfT hnS hnT φ hφ hbit heq')
      have hparx : T.parent (f x) = T.spineAt (φ qx) := T.child_parent_eq hfxmem
      have hLt : IsLCA T (T.spineAt (φ qx)) (f x) (f y) := by
        simpa only [hparx] using T.siblings_lca hparT hfxyn
      rw [hfw]
      exact hLt
    · -- qy < qx
      have hltq : qy.val + 1 < S.spine.card := by
        have := Fin.lt_def.mp hgt
        have := qx.isLt
        omega
      have hLsrc : IsLCA S (S.spineAt qy) y x :=
        lca_leaf_leaf S hfS hnS hy hx hqy hqx hgt
      have hwq : w = S.spineAt qy := S.lca_unique hw (lca_symm hLsrc)
      have hfw : f w = T.spineAt (φ qy) := by
        have hwsp : w ∈ S.spine := by rw [hwq]; exact S.mem_spineAt qy
        exact hf_spine hwsp qy hwq.symm
      obtain ⟨hltT, hbT, hyeq⟩ := hf_side hy qy hqy hltq
      have hφlt : φ qy < φ qx := hφ hgt
      have hLt0 := sideLeaf_lca_later T hsT hfT (φ qy) hltT hbT hφlt
        (Y := f x) (Or.inr hfxmem)
      have hLt := lca_symm hLt0
      rw [hfw, hyeq]
      exact hLt


theorem two_le_n_of_spine_pos (T : RootedTree) (h : 0 < T.spine.card) : 2 ≤ T.n := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_pos.mp h
  obtain ⟨v, huv, hne⟩ := (T.mem_spine u).mp hu
  have huLt := u.isLt
  have hvLt := v.isLt
  have hval : u.val ≠ v.val := by
    intro he
    exact hne (Fin.ext he)
  omega

theorem word_get_eq_wordBit (T : RootedTree) (i : Fin T.word.length) :
    T.word.get i = T.wordBit ⟨i.val, by
      have hi := i.isLt
      have hlen := word_length_eq T
      omega⟩ := by
  let i' : Fin (List.ofFn (fun k : Fin T.spine.card => T.wordBit k)).length :=
    ⟨i.val, by
      have hi := i.isLt
      have hw := word_length_eq T
      have hlen : (List.ofFn (fun k : Fin T.spine.card => T.wordBit k)).length = T.spine.card :=
        List.length_ofFn
      omega⟩
  have hget : T.word.get i =
      (List.ofFn (fun k : Fin T.spine.card => T.wordBit k)).get i' := rfl
  rw [hget, List.get_ofFn]
  simp [i']

theorem embeds_of_wordLe (S T : RootedTree)
    (hsS : ¬ Embeds Shape.star3.tree S)
    (hfS : ¬ Embeds (Shape.fork 0 2 2).tree S)
    (hsT : ¬ Embeds Shape.star3.tree T)
    (hfT : ¬ Embeds (Shape.fork 0 2 2).tree T)
    (hle : WordLe S.word T.word) : Embeds S T := by
  classical
  by_cases hmS : S.spine.card = 0
  · -- S is the singleton tree
    have hnot2 : ¬ 2 ≤ S.n := by
      intro hn
      have hmem := S.root_mem_spine_of_two_le hn
      have hpos : 0 < S.spine.card := Finset.card_pos.mpr ⟨S.root, hmem⟩
      omega
    have hSn : S.n = 1 := by
      have hpos := S.nonempty
      omega
    let f : Fin S.n → Fin T.n := fun _ => T.root
    have hfinj : Function.Injective f := by
      intro a b _
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      omega
    refine ⟨f, hfinj, ?_⟩
    intro w u v hw
    have hw' : f w = T.root := rfl
    have hu' : f u = T.root := rfl
    have hv' : f v = T.root := rfl
    simpa [f] using T.lca_self (T.ancestor_refl T.root)
  · have hposS : 0 < S.spine.card := Nat.pos_of_ne_zero hmS
    have hnS : 2 ≤ S.n := two_le_n_of_spine_pos S hposS
    obtain ⟨f0, hf0mono, hf0le⟩ := exists_strictMono_of_wordLe hle
    have hposSW : 0 < S.word.length := by
      rw [word_length_eq]; exact hposS
    let i0S : Fin S.word.length := ⟨0, hposSW⟩
    have hposTW : 0 < T.word.length := by
      have := (f0 i0S).isLt
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
    have hposT : 0 < T.spine.card := by
      rw [← word_length_eq]; exact hposTW
    have hnT : 2 ≤ T.n := two_le_n_of_spine_pos T hposT
    let eS : Fin S.spine.card → Fin S.word.length := fun i =>
      ⟨i.val, by have := i.isLt; have hlen := word_length_eq S; omega⟩
    let eT : Fin T.word.length → Fin T.spine.card := fun j =>
      ⟨j.val, by have := j.isLt; have hlen := word_length_eq T; omega⟩
    let φ : Fin S.spine.card → Fin T.spine.card := fun i => eT (f0 (eS i))
    have hφ : StrictMono φ := by
      intro i j hij
      have hltv : i.val < j.val := hij
      have h1 : (f0 (eS i)).val < (f0 (eS j)).val := by
        have := hf0mono (show eS i < eS j from Fin.lt_def.mpr hltv)
        exact this
      exact Fin.lt_def.mpr h1
    have hbit : ∀ i, S.wordBit i ≤ T.wordBit (φ i) := by
      intro i
      have h := hf0le (eS i)
      rw [word_get_eq_wordBit S (eS i)] at h
      have hgetT : T.word.get (f0 (eS i)) = T.wordBit (φ i) := by
        rw [word_get_eq_wordBit T (f0 (eS i))]
      rw [hgetT] at h
      exact h
    let F := wordMap S T hsS hfS hsT hfT hnS φ hφ hbit
    have hFinj : Function.Injective F :=
      wordMap_injective S T hsS hfS hsT hfT hnS hnT φ hφ hbit
    have hFanc : ∀ x y, Ancestor S x y → Ancestor T (F x) (F y) :=
      fun x y h => wordMap_ancestor S T hsS hfS hsT hfT hnS φ hφ hbit h
    have hFlca : ∀ w x y, IsLCA S w x y → S.Incomp x y →
        IsLCA T (F w) (F x) (F y) :=
      fun w x y hl hn => wordMap_lca_incomp S T hsS hfS hsT hfT hnS hnT φ hφ hbit hl hn
    exact embeds_of_order_and_incomp F hFinj hFanc hFlca

end WeakTree3.RootedTree
