import Tree3StarTools
import Tree3RemainingWitnesses

/-! Spider shape tools for the F(1,1,1) opening. -/
set_option maxHeartbeats 12000000
open scoped BigOperators
namespace WeakTree3.RootedTree

def armSet (T : RootedTree) (u : Fin T.n) : Finset (Fin T.n) :=
  Finset.univ.filter (fun v =>
    ((List.range (T.n + 1)).any (fun k => decide ((T.parent^[k]) v = u))) = true)

theorem mem_armSet (T : RootedTree) (u v : Fin T.n) :
    v ∈ T.armSet u ↔ Ancestor T u v := by
  unfold armSet
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hb⟩
    have hany : ∃ k ∈ List.range (T.n + 1), (T.parent^[k]) v = u := by
      have h' := List.any_eq_true.mp hb
      obtain ⟨k, hk, hkd⟩ := h'
      exact ⟨k, hk, of_decide_eq_true hkd⟩
    obtain ⟨k, hk, hku⟩ := hany
    have hk' := List.mem_range.mp hk
    exact ⟨k, by omega, hku⟩
  · rintro ⟨k, hk, hku⟩
    refine ⟨Finset.mem_univ v, ?_⟩
    apply List.any_eq_true.mpr
    exact ⟨k, List.mem_range.mpr (by omega), decide_eq_true hku⟩

def armLen (T : RootedTree) (u : Fin T.n) : Nat :=
  (T.armSet u).card

theorem armLen_pos (T : RootedTree) (u : Fin T.n) : 1 ≤ T.armLen u := by
  classical
  unfold armLen
  apply Finset.card_pos.mpr
  exact ⟨u, (T.mem_armSet u u).mpr (T.ancestor_refl u)⟩

theorem armLen_le_pred (T : RootedTree) {u : Fin T.n} (hu : u ≠ T.root) :
    T.armLen u ≤ T.n - 1 := by
  classical
  unfold armLen
  have hsub : T.armSet u ⊆ Finset.univ.erase T.root := by
    intro v hv
    have hvu : Ancestor T u v := (T.mem_armSet u v).mp hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
    intro heq
    apply hu
    rw [heq] at hvu
    exact T.ancestor_antisymm hvu (T.root_ancestor u)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ T.root), Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

noncomputable def armRank (T : RootedTree) (u v : Fin T.n) : Nat :=
  if hv : v ∈ T.armSet u then
    (((T.armSet u).orderIsoOfFin rfl).symm ⟨v, hv⟩).val
  else 0

theorem armRank_of_mem (T : RootedTree) (u v : Fin T.n)
    (hv : v ∈ T.armSet u) :
    T.armRank u v = (((T.armSet u).orderIsoOfFin rfl).symm ⟨v, hv⟩).val := by
  simp [armRank, hv]

noncomputable def armAt (T : RootedTree) (u : Fin T.n) (r : Nat)
    (hr : r < (T.armSet u).card) : Fin T.n :=
  (((T.armSet u).orderIsoOfFin rfl) ⟨r, hr⟩).val

theorem mem_armAt (T : RootedTree) (u : Fin T.n) (r : Nat)
    (hr : r < (T.armSet u).card) : T.armAt u r hr ∈ T.armSet u :=
  (((T.armSet u).orderIsoOfFin rfl) ⟨r, hr⟩).property

theorem armRank_armAt (T : RootedTree) (u : Fin T.n) (r : Nat)
    (hr : r < (T.armSet u).card) :
    T.armRank u (T.armAt u r hr) = r := by
  rw [T.armRank_of_mem u _ (T.mem_armAt u r hr)]
  dsimp only [armAt]
  exact congrArg Fin.val (((T.armSet u).orderIsoOfFin rfl).symm_apply_apply ⟨r, hr⟩)

theorem armRank_le_iff (T : RootedTree) (u : Fin T.n) {v w : Fin T.n}
    (hv : v ∈ T.armSet u) (hw : w ∈ T.armSet u) :
    T.armRank u v ≤ T.armRank u w ↔ v.val ≤ w.val := by
  classical
  rw [T.armRank_of_mem u v hv, T.armRank_of_mem u w hw]
  let e := (T.armSet u).orderIsoOfFin rfl
  have h := e.le_iff_le (x := e.symm ⟨v, hv⟩) (y := e.symm ⟨w, hw⟩)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  have hfin : (e.symm ⟨v, hv⟩ : Fin (T.armSet u).card) ≤ e.symm ⟨w, hw⟩ ↔
      (e.symm ⟨v, hv⟩).val ≤ (e.symm ⟨w, hw⟩).val := Fin.le_def
  have hsub : (⟨v, hv⟩ : ↥(T.armSet u)) ≤ ⟨w, hw⟩ ↔ v.val ≤ w.val := Iff.rfl
  exact hfin.symm.trans (h.symm.trans hsub)

theorem armAt_val_le_iff (T : RootedTree) (u : Fin T.n) (r s : Nat)
    (hr : r < (T.armSet u).card) (hs : s < (T.armSet u).card) :
    r ≤ s ↔ (T.armAt u r hr).val ≤ (T.armAt u s hs).val := by
  let e := (T.armSet u).orderIsoOfFin rfl
  have h := e.le_iff_le (x := ⟨r, hr⟩) (y := ⟨s, hs⟩)
  simpa [armAt, Fin.le_def] using h.symm

theorem armRank_self_zero (T : RootedTree)
    {u : Fin T.n} (hu : u ∈ T.children T.root) :
    T.armRank u u = 0 := by
  classical
  by_contra hne
  have hpos : 0 < T.armRank u u := by omega
  have humem : u ∈ T.armSet u := (T.mem_armSet u u).mpr (T.ancestor_refl u)
  have hcard : 0 < (T.armSet u).card := Finset.card_pos.mpr ⟨u, humem⟩
  let w := T.armAt u 0 hcard
  have hwmem := T.mem_armAt u 0 hcard
  have hwr : T.armRank u w = 0 := by
    have := T.armRank_armAt u 0 hcard
    simpa [w] using this
  have hle_val : u.val ≤ w.val := T.ancestor_le ((T.mem_armSet u w).mp hwmem)
  have hle_rank := (T.armRank_le_iff u humem hwmem).mpr hle_val
  rw [hwr] at hle_rank
  omega

theorem armAt_zero_eq (T : RootedTree)
    {u : Fin T.n} (hu : u ∈ T.children T.root)
    (hcard : 0 < (T.armSet u).card) :
    T.armAt u 0 hcard = u := by
  classical
  have humem : u ∈ T.armSet u := (T.mem_armSet u u).mpr (T.ancestor_refl u)
  have hwmem := T.mem_armAt u 0 hcard
  have hr_u : T.armRank u u = 0 := T.armRank_self_zero hu
  have hr_w : T.armRank u (T.armAt u 0 hcard) = 0 := by
    have := T.armRank_armAt u 0 hcard
    simpa using this
  have h1 : (T.armAt u 0 hcard).val ≤ u.val :=
    (T.armRank_le_iff u hwmem humem).mp (by rw [hr_w, hr_u])
  have h2 : u.val ≤ (T.armAt u 0 hcard).val :=
    (T.armRank_le_iff u humem hwmem).mp (by rw [hr_w, hr_u])
  exact Fin.ext (Nat.le_antisymm h1 h2)

theorem armSet_chain (T : RootedTree)
    (h111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    {u : Fin T.n} (hu : u ∈ T.children T.root)
    {v w : Fin T.n} (hv : v ∈ T.armSet u) (hw : w ∈ T.armSet u) :
    Ancestor T v w ↔ v.val ≤ w.val := by
  constructor
  · intro h; exact T.ancestor_le h
  · intro hle
    have hu0 : u ≠ T.root := ((T.mem_children u T.root).mp hu).1
    have hav := (T.mem_armSet u v).mp hv
    have haw := (T.mem_armSet u w).mp hw
    rcases T.descendants_comparable_of_noF111 h111 hu0 hav haw with h | h
    · exact h
    · have hwv := T.ancestor_le h
      have he : v = w := Fin.ext (by omega)
      rw [he]
      exact T.ancestor_refl w

theorem arm_parent_rank (T : RootedTree)
    (h111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    {u : Fin T.n} (hu : u ∈ T.children T.root)
    {v : Fin T.n} (hv : v ∈ T.armSet u) (hne : v ≠ u) :
    ∃ hp : T.parent v ∈ T.armSet u,
      T.armRank u (T.parent v) + 1 = T.armRank u v := by
  classical
  have hu0 : u ≠ T.root := ((T.mem_children u T.root).mp hu).1
  have hvu : Ancestor T u v := (T.mem_armSet u v).mp hv
  have hv0 : v ≠ T.root := by
    intro hvr
    rw [hvr] at hvu
    exact hu0 (T.ancestor_antisymm hvu (T.root_ancestor u))
  have hpu : Ancestor T u (T.parent v) := T.ancestor_to_parent hvu (Ne.symm hne)
  have hp : T.parent v ∈ T.armSet u := (T.mem_armSet u _).mpr hpu
  refine ⟨hp, ?_⟩
  have hpne : T.parent v ≠ v := T.child_parent_ne hv0
  have hlt_val : (T.parent v).val < v.val := by
    have hle := T.parent_le v
    have hne' : (T.parent v).val ≠ v.val := fun he => hpne (Fin.ext he)
    omega
  have hlt_rank : T.armRank u (T.parent v) < T.armRank u v := by
    have hle_rank : T.armRank u (T.parent v) ≤ T.armRank u v :=
      (T.armRank_le_iff u hp hv).mpr (le_of_lt hlt_val)
    by_contra hnot
    have heq : T.armRank u (T.parent v) = T.armRank u v := by omega
    have h1 : (T.parent v).val ≤ v.val :=
      (T.armRank_le_iff u hp hv).mp (le_of_eq heq)
    have h2 : v.val ≤ (T.parent v).val :=
      (T.armRank_le_iff u hv hp).mp (le_of_eq heq.symm)
    exact hpne (Fin.ext (Nat.le_antisymm h1 h2))
  have hno_gap : ¬ T.armRank u (T.parent v) + 1 < T.armRank u v := by
    intro hgap
    have hv_lt_card : T.armRank u v < (T.armSet u).card := by
      rw [T.armRank_of_mem u v hv]
      exact (((T.armSet u).orderIsoOfFin rfl).symm ⟨v, hv⟩).isLt
    let r := T.armRank u (T.parent v) + 1
    have hr : r < (T.armSet u).card := by omega
    let w := T.armAt u r hr
    have hwmem := T.mem_armAt u r hr
    have hwr : T.armRank u w = r := by
      have := T.armRank_armAt u r hr
      simpa [w] using this
    have h1rank : T.armRank u (T.parent v) < T.armRank u w := by omega
    have h2rank : T.armRank u w < T.armRank u v := by omega
    have hpw_val : (T.parent v).val ≤ w.val :=
      (T.armRank_le_iff u hp hwmem).mp (le_of_lt h1rank)
    have hwv_val : w.val ≤ v.val :=
      (T.armRank_le_iff u hwmem hv).mp (le_of_lt h2rank)
    have hpw_ne : (T.parent v).val ≠ w.val := by
      intro he
      have hpq : T.parent v = w := Fin.ext he
      have : T.armRank u (T.parent v) = T.armRank u w := by rw [hpq]
      omega
    have hwv_ne : w.val ≠ v.val := by
      intro he
      have hpq : w = v := Fin.ext he
      have : T.armRank u w = T.armRank u v := by rw [hpq]
      omega
    have hpw_lt : (T.parent v).val < w.val := by omega
    have hwv_lt : w.val < v.val := by omega
    have hwv_anc : Ancestor T w v :=
      (T.armSet_chain h111 hu hwmem hv).mpr (le_of_lt hwv_lt)
    have hw_parent : Ancestor T w (T.parent v) :=
      T.ancestor_to_parent hwv_anc (by intro he; exact hwv_ne (congrArg Fin.val he))
    have hle_parent := T.ancestor_le hw_parent
    omega
  omega

def rootChildren (T : RootedTree) : Finset (Fin T.n) :=
  Finset.univ.filter (fun u => decide (u ≠ T.root ∧ T.parent u = T.root))

theorem mem_rootChildren (T : RootedTree) (u : Fin T.n) :
    u ∈ T.rootChildren ↔ u ∈ T.children T.root := by
  classical
  rw [T.mem_children]
  unfold rootChildren
  simp

theorem rootChildren_eq_children (T : RootedTree) :
    T.rootChildren = T.children T.root := by
  ext u
  exact T.mem_rootChildren u

def spiderCount (T : RootedTree) (k : Nat) : Nat :=
  ((T.rootChildren).filter (fun u => k ≤ T.armLen u)).card

theorem spiderCount_zero' (T : RootedTree) :
    T.spiderCount 0 = (T.children T.root).card := by
  classical
  unfold spiderCount
  rw [T.rootChildren_eq_children]
  congr 1
  ext u
  simp

theorem spiderCount_zero_eq_one (T : RootedTree) :
    T.spiderCount 0 = T.spiderCount 1 := by
  classical
  unfold spiderCount
  congr 1
  ext u
  constructor
  · intro hu
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu'.1, T.armLen_pos u⟩
  · intro hu
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu'.1, by omega⟩

theorem spiderCount_anti (T : RootedTree) {k l : Nat} (hkl : k ≤ l) :
    T.spiderCount l ≤ T.spiderCount k := by
  classical
  unfold spiderCount
  apply Finset.card_le_card
  intro u hu
  have hu' := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hu'.1, le_trans hkl hu'.2⟩

theorem spiderCount_eq_zero_of_zero (T : RootedTree) {m k : Nat}
    (hm : T.spiderCount m = 0) (hkm : m ≤ k) : T.spiderCount k = 0 := by
  have h := T.spiderCount_anti hkm
  omega

theorem spiderCount_eq_zero_of_le_n (T : RootedTree) {k : Nat} (hk : T.n ≤ k) :
    T.spiderCount k = 0 := by
  classical
  unfold spiderCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hu' := Finset.mem_filter.mp hu
  have hu0 : u ≠ T.root := ((T.mem_children u T.root).mp hu'.1).1
  have hle := T.armLen_le_pred hu0
  omega

noncomputable def spiderOrder (T : RootedTree) (a : Nat) : Nat :=
  ((Finset.range T.n).filter (fun k => 1 ≤ k ∧ a ≤ T.spiderCount k)).card

theorem spiderOrder_le_pred (T : RootedTree) (a : Nat) :
    T.spiderOrder a ≤ T.n - 1 := by
  classical
  unfold spiderOrder
  have hsub : (Finset.range T.n).filter (fun k => 1 ≤ k ∧ a ≤ T.spiderCount k) ⊆
      Finset.Icc 1 (T.n - 1) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hklt := Finset.mem_range.mp hk'.1
    exact Finset.mem_Icc.mpr ⟨hk'.2.1, by omega⟩
  have h := Finset.card_le_card hsub
  have hcard : (Finset.Icc 1 (T.n - 1)).card = T.n - 1 := by
    rw [Nat.card_Icc]
    have := T.nonempty
    omega
  omega

theorem le_spiderCount_iff_le_spiderOrder (T : RootedTree) {a k : Nat}
    (ha : 1 ≤ a) (hk : 1 ≤ k) :
    a ≤ T.spiderCount k ↔ k ≤ T.spiderOrder a := by
  classical
  let S := (Finset.range T.n).filter (fun j => 1 ≤ j ∧ a ≤ T.spiderCount j)
  have hdown : ∀ j ∈ S, ∀ i, 1 ≤ i → i ≤ j → i ∈ S := by
    intro j hj i hi1 hij
    have hj' := Finset.mem_filter.mp hj
    have hjrange := Finset.mem_range.mp hj'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨hi1, le_trans hj'.2.2 (T.spiderCount_anti hij)⟩⟩
  constructor
  · intro hle
    have hmem : k ∈ S := by
      have hklt : k < T.n := by
        by_contra hge
        have hT : T.n ≤ k := by omega
        have hz := T.spiderCount_eq_zero_of_le_n hT
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, ⟨hk, hle⟩⟩
    have hsub : Finset.Icc 1 k ⊆ S := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      exact hdown k hmem i hi'.1 hi'.2
    have hc := Finset.card_le_card hsub
    have hcard : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
    have hScard : S.card = T.spiderOrder a := rfl
    omega
  · intro hle
    by_contra hlt
    have hnot : ¬ a ≤ T.spiderCount k := by omega
    have hklt : k < T.n := by
      have hop := T.spiderOrder_le_pred a
      omega
    have hsub : S ⊆ Finset.Icc 1 (k - 1) := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjpos := hj'.2.1
      by_contra hnotmem
      have hjk : k ≤ j := by
        have hnot' : ¬ (1 ≤ j ∧ j ≤ k - 1) := by
          intro hcon
          exact hnotmem (Finset.mem_Icc.mpr hcon)
        omega
      have hkj : k ∈ S := hdown j hj k hk hjk
      exact hnot (Finset.mem_filter.mp hkj).2.2
    have hc := Finset.card_le_card hsub
    have hcard : (Finset.Icc 1 (k - 1)).card = k - 1 := by rw [Nat.card_Icc]; omega
    have hScard : S.card = T.spiderOrder a := rfl
    omega

theorem spiderCount_eq_sum_indicator (T : RootedTree) (k : Nat) :
    T.spiderCount k =
      ∑ u ∈ T.children T.root, (if k ≤ T.armLen u then 1 else 0) := by
  classical
  unfold spiderCount
  rw [T.rootChildren_eq_children]
  rw [Finset.card_filter]

theorem sum_spiderCount_eq_sum_armLen (T : RootedTree) :
    (∑ k ∈ Finset.range T.n, T.spiderCount k) =
      (T.children T.root).card +
        (T.children T.root).sum (fun u => T.armLen u) := by
  classical
  simp_rw [T.spiderCount_eq_sum_indicator]
  rw [Finset.sum_comm]
  have hinner : ∀ u ∈ T.children T.root,
      (∑ k ∈ Finset.range T.n, (if k ≤ T.armLen u then (1:Nat) else 0)) =
        1 + T.armLen u := by
    intro u hu
    have hu0 : u ≠ T.root := ((T.mem_children u T.root).mp hu).1
    have hlt := T.armLen_le_pred hu0
    have hsum : (∑ k ∈ Finset.range T.n, (if k ≤ T.armLen u then (1:Nat) else 0)) =
        (((Finset.range T.n).filter (fun k => k ≤ T.armLen u)).card) := by
      rw [Finset.card_filter]
    rw [hsum]
    have hf : (Finset.range T.n).filter (fun k => k ≤ T.armLen u) =
        Finset.range (T.armLen u + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
    omega
  have hcongr : (∑ u ∈ T.children T.root,
      (∑ k ∈ Finset.range T.n, (if k ≤ T.armLen u then (1:Nat) else 0))) =
      ∑ u ∈ T.children T.root, (1 + T.armLen u) :=
    Finset.sum_congr rfl hinner
  rw [hcongr, Finset.sum_add_distrib]
  have hcard : (∑ u ∈ T.children T.root, (1:Nat)) = (T.children T.root).card := by
    simp
  rw [hcard]

/-! ### Root children and arms -/

theorem ancestor_of_parent_root (T : RootedTree) {u w : Fin T.n}
    (hw : T.parent w = T.root) (h : Ancestor T u w) : u = w ∨ u = T.root := by
  obtain ⟨k, hk, hku⟩ := h
  rcases k with _ | k
  · left
    simpa using hku.symm
  · right
    rw [Function.iterate_succ_apply, hw] at hku
    rw [← hku]
    exact T.iterate_root_star k

theorem root_child_exists_unique (T : RootedTree) {v : Fin T.n} (hv : v ≠ T.root) :
    ∃! u : Fin T.n, u ∈ T.children T.root ∧ Ancestor T u v := by
  classical
  obtain ⟨u, hu, huv⟩ := T.child_on_path (T.root_ancestor v) (Ne.symm hv)
  refine ⟨u, ⟨hu, huv⟩, ?_⟩
  rintro w ⟨hw, hwv⟩
  rcases T.common_ancestors_comparable huv hwv with h | h
  · have hwpar : T.parent w = T.root := ((T.mem_children w T.root).mp hw).2
    rcases T.ancestor_of_parent_root hwpar h with heq | huroot
    · exact heq.symm
    · exact False.elim (((T.mem_children u T.root).mp hu).1 huroot)
  · have hupar : T.parent u = T.root := ((T.mem_children u T.root).mp hu).2
    rcases T.ancestor_of_parent_root hupar h with heq | hwroot
    · exact heq
    · exact False.elim (((T.mem_children w T.root).mp hw).1 hwroot)

noncomputable def rootChild (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root) : Fin T.n :=
  Classical.choose (T.root_child_exists_unique hv)

theorem rootChild_spec (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root) :
    T.rootChild v hv ∈ T.children T.root ∧ Ancestor T (T.rootChild v hv) v :=
  (Classical.choose_spec (T.root_child_exists_unique hv)).1

theorem rootChild_mem (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root) :
    T.rootChild v hv ∈ T.children T.root := (T.rootChild_spec v hv).1

theorem rootChild_anc (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root) :
    Ancestor T (T.rootChild v hv) v := (T.rootChild_spec v hv).2

theorem rootChild_eq (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root)
    (u : Fin T.n) (hu : u ∈ T.children T.root) (hanc : Ancestor T u v) :
    T.rootChild v hv = u :=
  ((Classical.choose_spec (T.root_child_exists_unique hv)).2 u ⟨hu, hanc⟩).symm

theorem spider_size (T : RootedTree) :
    T.n = 1 + (T.children T.root).sum (fun u => T.armLen u) := by
  classical
  let C := T.children T.root
  have hdisj : Set.PairwiseDisjoint (↑C) T.armSet := by
    intro u hu w hw hne
    apply Finset.disjoint_left.mpr
    intro v hvu hvw
    have hau := (T.mem_armSet u v).mp hvu
    have haw := (T.mem_armSet w v).mp hvw
    rcases T.common_ancestors_comparable hau haw with h | h
    · have hwpar : T.parent w = T.root := ((T.mem_children w T.root).mp hw).2
      rcases T.ancestor_of_parent_root hwpar h with heq | huroot
      · exact hne heq
      · exact False.elim (((T.mem_children u T.root).mp hu).1 huroot)
    · have hupar : T.parent u = T.root := ((T.mem_children u T.root).mp hu).2
      rcases T.ancestor_of_parent_root hupar h with heq | hwroot
      · exact hne heq.symm
      · exact False.elim (((T.mem_children w T.root).mp hw).1 hwroot)
  have hcover : C.biUnion T.armSet = Finset.univ.erase T.root := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
      intro hvr
      have hauv := (T.mem_armSet u v).mp hvu
      rw [hvr] at hauv
      exact ((T.mem_children u T.root).mp hu).1
        (T.ancestor_antisymm hauv (T.root_ancestor u))
    · intro hv
      have hv' := Finset.mem_erase.mp hv
      have hvroot : v ≠ T.root := hv'.1
      have hmemC : T.rootChild v hvroot ∈ C := T.rootChild_mem v hvroot
      have hanc := T.rootChild_anc v hvroot
      exact Finset.mem_biUnion.mpr
        ⟨T.rootChild v hvroot, hmemC, (T.mem_armSet _ v).mpr hanc⟩
  have hcard := congrArg Finset.card hcover
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ T.root),
    Finset.card_univ, Fintype.card_fin] at hcard
  have hsum_eq : (T.children T.root).sum (fun u => T.armLen u) = T.n - 1 := by
    simpa [C, RootedTree.armLen] using hcard
  have hn : 1 ≤ T.n := T.nonempty
  omega

theorem sum_positive_spiderCount_eq_sum_armLen (T : RootedTree) :
    (∑ j ∈ Finset.range (T.n - 1), T.spiderCount (j + 1)) =
      (T.children T.root).sum (fun u => T.armLen u) := by
  classical
  have hsum := T.sum_spiderCount_eq_sum_armLen
  have hn := T.nonempty
  have hsplit : (∑ k ∈ Finset.range T.n, T.spiderCount k) =
      T.spiderCount 0 + ∑ j ∈ Finset.range (T.n - 1), T.spiderCount (j + 1) := by
    have h := Finset.sum_range_succ' (f := T.spiderCount) (n := T.n - 1)
    have hn' : T.n - 1 + 1 = T.n := by omega
    simpa [hn', Nat.add_comm] using h
  rw [T.spiderCount_zero'] at hsplit
  omega

theorem spiderOrder_eq_sum_indicator (T : RootedTree) (a : Nat) :
    T.spiderOrder a =
      ∑ k ∈ Finset.range T.n,
        (if (1 ≤ k ∧ a ≤ T.spiderCount k) then (1:Nat) else 0) := by
  classical
  unfold spiderOrder
  rw [Finset.card_filter]

theorem sum_spiderOrder_Icc_le_sum_armLen (T : RootedTree) (m : Nat) :
    (∑ a ∈ Finset.Icc 1 m, T.spiderOrder a) ≤
      (T.children T.root).sum (fun u => T.armLen u) := by
  classical
  have hpos := T.sum_positive_spiderCount_eq_sum_armLen
  simp_rw [T.spiderOrder_eq_sum_indicator]
  rw [Finset.sum_comm]
  have hle : (∑ k ∈ Finset.range T.n,
        ∑ a ∈ Finset.Icc 1 m,
          (if (1 ≤ k ∧ a ≤ T.spiderCount k) then (1:Nat) else 0)) ≤
      ∑ j ∈ Finset.range (T.n - 1), T.spiderCount (j + 1) := by
    have hn := T.nonempty
    have hsplit : (∑ k ∈ Finset.range T.n,
        ∑ a ∈ Finset.Icc 1 m,
          (if (1 ≤ k ∧ a ≤ T.spiderCount k) then (1:Nat) else 0)) =
        ∑ j ∈ Finset.range (T.n - 1),
          ∑ a ∈ Finset.Icc 1 m,
            (if (1 ≤ j + 1 ∧ a ≤ T.spiderCount (j + 1)) then (1:Nat) else 0) := by
      have h := Finset.sum_range_succ' (f := fun k =>
        ∑ a ∈ Finset.Icc 1 m,
          (if (1 ≤ k ∧ a ≤ T.spiderCount k) then (1:Nat) else 0)) (n := T.n - 1)
      have hn' : T.n - 1 + 1 = T.n := by omega
      simpa [hn', Nat.add_comm] using h
    rw [hsplit]
    apply Finset.sum_le_sum
    intro j _
    have hk : 1 ≤ j + 1 := by omega
    have hinner : (∑ a ∈ Finset.Icc 1 m,
          (if (1 ≤ j + 1 ∧ a ≤ T.spiderCount (j + 1)) then (1:Nat) else 0)) =
        ((Finset.Icc 1 m).filter (fun a => a ≤ T.spiderCount (j + 1))).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a ≤ T.spiderCount (j + 1) <;> simp [hk, h]
    rw [hinner]
    have hsub : ((Finset.Icc 1 m).filter (fun a => a ≤ T.spiderCount (j + 1))) ⊆
        Finset.Icc 1 (T.spiderCount (j + 1)) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have haI := Finset.mem_Icc.mp ha'.1
      exact Finset.mem_Icc.mpr ⟨haI.1, ha'.2⟩
    have hc := Finset.card_le_card hsub
    have hcard : (Finset.Icc 1 (T.spiderCount (j + 1))).card =
        T.spiderCount (j + 1) := by
      rw [Nat.card_Icc]; omega
    omega
  exact le_trans hle (le_of_eq hpos)

theorem spider_size_of_zero (T : RootedTree) {m : Nat}
    (hm : T.spiderCount m = 0) :
    T.n = 1 + ∑ j ∈ Finset.range (m - 1), T.spiderCount (j + 1) := by
  classical
  have hsum := T.sum_spiderCount_eq_sum_armLen
  have hsize := T.spider_size
  have hn := T.nonempty
  have hsplit : (∑ k ∈ Finset.range T.n, T.spiderCount k) =
      T.spiderCount 0 + ∑ j ∈ Finset.range (T.n - 1), T.spiderCount (j + 1) := by
    have h := Finset.sum_range_succ' (f := T.spiderCount) (n := T.n - 1)
    have hn' : T.n - 1 + 1 = T.n := by omega
    simpa [hn', Nat.add_comm] using h
  have hshift : (∑ j ∈ Finset.range (T.n - 1), T.spiderCount (j + 1)) =
      ∑ j ∈ Finset.range (m - 1), T.spiderCount (j + 1) := by
    apply sum_range_eq_of_zero (f := fun j => T.spiderCount (j + 1))
      (n := T.n - 1) (m := m - 1)
    · intro j hj
      apply T.spiderCount_eq_zero_of_le_n
      omega
    · intro j hj
      have hjm : m ≤ j + 1 := by omega
      have hle := T.spiderCount_anti hjm
      omega
  rw [T.spiderCount_zero'] at hsplit
  omega

theorem spiderCount_le_rootChildren_card (T : RootedTree) (k : Nat) :
    T.spiderCount k ≤ T.rootChildren.card := by
  unfold spiderCount
  exact Finset.card_filter_le _ _

theorem spiderOrder_anti (T : RootedTree) {a b : Nat} (hab : a ≤ b) :
    T.spiderOrder b ≤ T.spiderOrder a := by
  classical
  unfold spiderOrder
  apply Finset.card_le_card
  intro k hk
  have hk' := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hk'.1, ⟨hk'.2.1, le_trans hab hk'.2.2⟩⟩

theorem spider_order_one_eq_of_count_le_one (T : RootedTree)
    (h1 : T.spiderCount 1 ≤ 1) :
    T.n = 1 + T.spiderOrder 1 := by
  classical
  let A := T.spiderOrder 1
  have hA : T.spiderOrder 1 = A := rfl
  have hm : T.spiderCount (A + 1) = 0 := by
    by_contra hnz
    have hpos : 1 ≤ T.spiderCount (A + 1) := by omega
    have hord := (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
      (k := A + 1) (by omega)).mp hpos
    omega
  have hsize := T.spider_size_of_zero hm
  have hsum : (∑ j ∈ Finset.range (A + 1 - 1), T.spiderCount (j + 1)) = A := by
    have hsub : (A + 1 - 1) = A := by omega
    rw [hsub]
    have hterm : ∀ j ∈ Finset.range A, T.spiderCount (j + 1) = 1 := by
      intro j hj
      have hjA : j < A := Finset.mem_range.mp hj
      have hle : 1 ≤ T.spiderCount (j + 1) :=
        (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
          (k := j + 1) (by omega)).mpr (by omega)
      have hle2 : T.spiderCount (j + 1) ≤ T.spiderCount 1 :=
        T.spiderCount_anti (by omega : 1 ≤ j + 1)
      omega
    have : (∑ j ∈ Finset.range A, T.spiderCount (j + 1)) =
        ∑ j ∈ Finset.range A, (1:Nat) := Finset.sum_congr rfl hterm
    rw [this]
    simp
  rw [hsum] at hsize
  exact hsize

theorem lca_root_of_distinct_rootChildren (T : RootedTree) {u w a b : Fin T.n}
    (hu : u ∈ T.children T.root) (hw : w ∈ T.children T.root) (hne : u ≠ w)
    (hau : Ancestor T u a) (hbw : Ancestor T w b) :
    IsLCA T T.root a b := by
  classical
  have ha0 : a ≠ T.root := by
    intro he
    have hura : Ancestor T u T.root := by rwa [he] at hau
    exact ((T.mem_children u T.root).mp hu).1
      (T.ancestor_antisymm hura (T.root_ancestor u))
  have hb0 : b ≠ T.root := by
    intro he
    have hurb : Ancestor T w T.root := by rwa [he] at hbw
    exact ((T.mem_children w T.root).mp hw).1
      (T.ancestor_antisymm hurb (T.root_ancestor w))
  refine ⟨T.root_ancestor a, T.root_ancestor b, ?_⟩
  intro z hza hzb
  by_contra hz
  have hz0 : z ≠ T.root := by
    intro he
    apply hz
    rw [he]
    exact T.root_ancestor T.root
  have hza' : Ancestor T (T.rootChild z hz0) a :=
    T.ancestor_trans (T.rootChild_anc z hz0) hza
  have hzb' : Ancestor T (T.rootChild z hz0) b :=
    T.ancestor_trans (T.rootChild_anc z hz0) hzb
  have hcu : T.rootChild z hz0 = u := by
    have h1 := T.rootChild_eq a ha0 u hu hau
    have h2 : T.rootChild a ha0 = T.rootChild z hz0 :=
      T.rootChild_eq a ha0 (T.rootChild z hz0) (T.rootChild_mem z hz0) hza'
    exact h2.symm.trans h1
  have hcw : T.rootChild z hz0 = w := by
    have h1 := T.rootChild_eq b hb0 w hw hbw
    have h2 : T.rootChild b hb0 = T.rootChild z hz0 :=
      T.rootChild_eq b hb0 (T.rootChild z hz0) (T.rootChild_mem z hz0) hzb'
    exact h2.symm.trans h1
  exact hne (hcu.symm.trans hcw)

theorem rootChild_congr (T : RootedTree) {z1 z2 : Fin T.n}
    (h1 : z1 ≠ T.root) (h2 : z2 ≠ T.root) (he : z1 = z2) :
    T.rootChild z1 h1 = T.rootChild z2 h2 := by
  cases he
  exact T.rootChild_eq z1 h1 _ (T.rootChild_mem z1 h2) (T.rootChild_anc z1 h2)

theorem armAt_parent_rank (T : RootedTree)
    (h111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    {b : Fin T.n} (hb : b ∈ T.children T.root) {r : Nat} (hrpos : 1 ≤ r)
    (hr : r < T.armLen b) :
    T.parent (T.armAt b r hr) = T.armAt b (r - 1) (by
      unfold RootedTree.armLen at hr; omega) := by
  classical
  have hbcard : r < (T.armSet b).card := by
    unfold RootedTree.armLen at hr; exact hr
  have hvmem : T.armAt b r hbcard ∈ T.armSet b := T.mem_armAt b r hbcard
  have hvne : T.armAt b r hbcard ≠ b := by
    intro he
    have h1 : T.armRank b (T.armAt b r hbcard) = r := T.armRank_armAt b r hbcard
    have h2 : T.armRank b b = 0 := T.armRank_self_zero hb
    rw [he] at h1
    omega
  obtain ⟨hp, hrank⟩ := T.arm_parent_rank h111 hb hvmem hvne
  have hrank2 : T.armRank b (T.parent (T.armAt b r hbcard)) + 1 = r := by
    have := T.armRank_armAt b r hbcard
    omega
  have hprank : T.armRank b (T.parent (T.armAt b r hbcard)) = r - 1 := by omega
  have hprev : r - 1 < (T.armSet b).card := by omega
  let w := T.armAt b (r - 1) hprev
  have hwmem : w ∈ T.armSet b := T.mem_armAt b (r - 1) hprev
  have hwrank : T.armRank b w = r - 1 := by
    have := T.armRank_armAt b (r - 1) hprev
    simpa [w] using this
  have hle1 : (T.parent (T.armAt b r hbcard)).val ≤ w.val :=
    (T.armRank_le_iff b hp hwmem).mp (by rw [hprank, hwrank])
  have hle2 : w.val ≤ (T.parent (T.armAt b r hbcard)).val :=
    (T.armRank_le_iff b hwmem hp).mp (by rw [hprank, hwrank])
  have heq : T.parent (T.armAt b r hbcard) = w :=
    Fin.ext (Nat.le_antisymm hle1 hle2)
  -- adjust the proof of `r < armLen b` (unfolding armLen)
  exact heq

/-- Threshold domination of arm counts gives a root-preserving embedding. -/
theorem embeds_of_spider_threshold {S T : RootedTree}
    (hS111 : ¬ Embeds (Shape.fork 1 1 1).tree S)
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (hthr : ∀ k, 1 ≤ k → S.spiderCount k ≤ T.spiderCount k) :
    Embeds S T := by
  classical
  have hthr_all : ∀ k, S.spiderCount k ≤ T.spiderCount k := by
    intro k
    by_cases hk : k = 0
    · subst k
      rw [S.spiderCount_zero_eq_one, T.spiderCount_zero_eq_one]
      exact hthr 1 (by decide)
    · exact hthr k (by omega)
  have hthr_filters : ∀ k,
      ((S.children S.root).filter (fun u => k ≤ S.armLen u)).card ≤
      ((T.children T.root).filter (fun u => k ≤ T.armLen u)).card :=
    fun k => hthr_all k
  obtain ⟨φ, hφinj, hφlen⟩ := exists_inj_threshold (S.children S.root) (T.children T.root)
    (fun u => S.armLen u) (fun u => T.armLen u) hthr_filters
  have hrank_lt : ∀ {u v : Fin S.n} (hv : v ∈ S.armSet u),
      S.armRank u v < (S.armSet u).card := by
    intro u v hv
    rw [S.armRank_of_mem u v hv]
    exact (((S.armSet u).orderIsoOfFin rfl).symm ⟨v, hv⟩).isLt
  let f : Fin S.n → Fin T.n := fun v =>
    if hv : v = S.root then T.root
    else
      let u : Fin S.n := S.rootChild v hv
      have hu : u ∈ S.children S.root := S.rootChild_mem v hv
      have hvu : v ∈ S.armSet u :=
        (S.mem_armSet u v).mpr (S.rootChild_anc v hv)
      let r := S.armRank u v
      have hrT : r < (T.armSet (φ ⟨u, hu⟩).val).card :=
        lt_of_lt_of_le (hrank_lt hvu) (hφlen ⟨u, hu⟩)
      T.armAt (φ ⟨u, hu⟩).val r hrT
  have hf_root : f S.root = T.root := by simp [f]
  have hf_nonroot : ∀ v (hv : v ≠ S.root),
      let u := S.rootChild v hv
      let hu : u ∈ S.children S.root := S.rootChild_mem v hv
      let hvu : v ∈ S.armSet u := (S.mem_armSet u v).mpr (S.rootChild_anc v hv)
      f v = T.armAt (φ ⟨u, hu⟩).val (S.armRank u v)
        (lt_of_lt_of_le (hrank_lt hvu) (hφlen ⟨u, hu⟩)) := by
    intro v hv
    simp [f, hv]
  have hf_mem : ∀ v (hv : v ≠ S.root),
      let u := S.rootChild v hv
      f v ∈ T.armSet (φ ⟨u, S.rootChild_mem v hv⟩).val := by
    intro v hv
    let u := S.rootChild v hv
    have hvu : v ∈ S.armSet u := (S.mem_armSet u v).mpr (S.rootChild_anc v hv)
    rw [hf_nonroot v hv]
    exact T.mem_armAt _ _ _
  have hSelf_zero : ∀ (b : Fin T.n) (hb : b ∈ T.children T.root),
      0 < (T.armSet b).card := by
    intro b hb
    exact Finset.card_pos.mpr
      ⟨b, (T.mem_armSet b b).mpr (T.ancestor_refl b)⟩
  have hAt_zero : ∀ (b : Fin T.n) (hb : b ∈ T.children T.root)
      (hcard : 0 < (T.armSet b).card),
      T.armAt b 0 hcard = b :=
    fun b hb hcard => T.armAt_zero_eq hb hcard
  -- injectivity
  have hf_inj : Function.Injective f := by
    intro v w heq
    by_cases hv : v = S.root
    · subst v
      by_cases hw : w = S.root
      · exact hw.symm
      · rw [hf_root] at heq
        let uw := S.rootChild w hw
        let b := (φ ⟨uw, S.rootChild_mem w hw⟩).val
        have hfwm : f w ∈ T.armSet b := by
          simpa [uw, b] using hf_mem w hw
        have hanc : Ancestor T b (f w) := (T.mem_armSet b _).mp hfwm
        rw [← heq] at hanc
        have hne := ((T.mem_children b T.root).mp (by
          simpa [b] using (φ ⟨uw, S.rootChild_mem w hw⟩).property)).1
        exact False.elim (hne (T.ancestor_antisymm hanc (T.root_ancestor b)))
    · by_cases hw : w = S.root
      · subst w
        rw [hf_root] at heq
        let uv := S.rootChild v hv
        let b := (φ ⟨uv, S.rootChild_mem v hv⟩).val
        have hfvm : f v ∈ T.armSet b := by
          simpa [uv, b] using hf_mem v hv
        have hanc : Ancestor T b (f v) := (T.mem_armSet b _).mp hfvm
        rw [heq] at hanc
        have hne := ((T.mem_children b T.root).mp (by
          simpa [b] using (φ ⟨uv, S.rootChild_mem v hv⟩).property)).1
        exact False.elim (hne (T.ancestor_antisymm hanc (T.root_ancestor b)))
      · let uv := S.rootChild v hv
        let uw := S.rootChild w hw
        have huv : uv ∈ S.children S.root := S.rootChild_mem v hv
        have huw : uw ∈ S.children S.root := S.rootChild_mem w hw
        have hmemv : f v ∈ T.armSet (φ ⟨uv, huv⟩).val := by
          simpa [uv] using hf_mem v hv
        have hmemw : f w ∈ T.armSet (φ ⟨uw, huw⟩).val := by
          simpa [uw] using hf_mem w hw
        have hancv : Ancestor T (φ ⟨uv, huv⟩).val (f v) :=
          (T.mem_armSet _ _).mp hmemv
        have hancw : Ancestor T (φ ⟨uw, huw⟩).val (f w) :=
          (T.mem_armSet _ _).mp hmemw
        have hne1 : (φ ⟨uv, huv⟩).val ≠ T.root :=
          ((T.mem_children _ T.root).mp (φ ⟨uv, huv⟩).property).1
        have hne2 : (φ ⟨uw, huw⟩).val ≠ T.root :=
          ((T.mem_children _ T.root).mp (φ ⟨uw, huw⟩).property).1
        have hfv_ne : f v ≠ T.root := by
          intro hfr
          have hroot : Ancestor T (φ ⟨uv, huv⟩).val T.root := by
            have h := hancv
            rw [hfr] at h
            exact h
          exact hne1 (T.ancestor_antisymm hroot (T.root_ancestor _))
        have hfw_ne : f w ≠ T.root := by
          intro hfr
          have hroot : Ancestor T (φ ⟨uw, huw⟩).val T.root := by
            have h := hancw
            rw [hfr] at h
            exact h
          exact hne2 (T.ancestor_antisymm hroot (T.root_ancestor _))
        have heq_arm : φ ⟨uv, huv⟩ = φ ⟨uw, huw⟩ := by
          have e1 : T.rootChild (f v) hfv_ne = (φ ⟨uv, huv⟩).val :=
            T.rootChild_eq (f v) hfv_ne _ (φ ⟨uv, huv⟩).property hancv
          have e2 : T.rootChild (f w) hfw_ne = (φ ⟨uw, huw⟩).val :=
            T.rootChild_eq (f w) hfw_ne _ (φ ⟨uw, huw⟩).property hancw
          apply Subtype.ext
          calc (φ ⟨uv, huv⟩).val = T.rootChild (f v) hfv_ne := e1.symm
            _ = T.rootChild (f w) hfw_ne :=
                T.rootChild_congr (z1 := f v) (z2 := f w) hfv_ne hfw_ne heq
            _ = (φ ⟨uw, huw⟩).val := e2
        have huvw : uv = uw := by
          have := hφinj heq_arm
          exact congrArg Subtype.val this
        have hvmem : v ∈ S.armSet uv :=
          (S.mem_armSet uv v).mpr (S.rootChild_anc v hv)
        have hwmem : w ∈ S.armSet uw :=
          (S.mem_armSet uw w).mpr (S.rootChild_anc w hw)
        have hvmem' : v ∈ S.armSet uw := by simpa [huvw] using hvmem
        have h1 : f v = T.armAt (φ ⟨uw, huw⟩).val (S.armRank uw v)
            (lt_of_lt_of_le (hrank_lt hvmem') (hφlen ⟨uw, huw⟩)) := by
          have h := hf_nonroot v hv
          simpa [uv, huvw] using h
        have h2 : f w = T.armAt (φ ⟨uw, huw⟩).val (S.armRank uw w)
            (lt_of_lt_of_le (hrank_lt hwmem) (hφlen ⟨uw, huw⟩)) := by
          simpa [uw] using hf_nonroot w hw
        have h3 := h1.symm.trans (heq.trans h2)
        have hval := congrArg Fin.val h3
        have hcardT : 0 < (T.armSet (φ ⟨uw, huw⟩).val).card :=
          hSelf_zero (φ ⟨uw, huw⟩).val (φ ⟨uw, huw⟩).property
        have hr_v : S.armRank uw v < (T.armSet (φ ⟨uw, huw⟩).val).card :=
          lt_of_lt_of_le (hrank_lt hvmem') (hφlen ⟨uw, huw⟩)
        have hr_w : S.armRank uw w < (T.armSet (φ ⟨uw, huw⟩).val).card :=
          lt_of_lt_of_le (hrank_lt hwmem) (hφlen ⟨uw, huw⟩)
        let e := (T.armSet (φ ⟨uw, huw⟩).val).orderIsoOfFin rfl
        have hfin : e ⟨S.armRank uw v, hr_v⟩ = e ⟨S.armRank uw w, hr_w⟩ := by
          apply Subtype.ext
          apply Fin.ext
          exact hval
        have hr_eq : S.armRank uw v = S.armRank uw w := by
          have := e.injective hfin
          exact congrArg Fin.val this
        have hval_le1 : v.val ≤ w.val :=
          (S.armRank_le_iff uw hvmem' hwmem).mp (le_of_eq hr_eq)
        have hval_le2 : w.val ≤ v.val :=
          (S.armRank_le_iff uw hwmem hvmem').mp (le_of_eq hr_eq.symm)
        exact Fin.ext (Nat.le_antisymm hval_le1 hval_le2)
  -- parent compatibility
  have hparent : ∀ v : Fin S.n, f (S.parent v) = T.parent (f v) := by
    intro v
    by_cases hv : v = S.root
    · subst v
      rw [S.parent_root, hf_root, T.parent_root]
    by_cases hp : S.parent v = S.root
    · have hvmem : v ∈ S.children S.root :=
        (S.mem_children v S.root).mpr ⟨hv, hp⟩
      have hfv_eq : f v = (φ ⟨v, hvmem⟩).val := by
        have h := hf_nonroot v hv
        have hveq : S.rootChild v hv = v :=
          S.rootChild_eq v hv v hvmem (S.ancestor_refl v)
        have hzero : S.armRank v v = 0 := S.armRank_self_zero hvmem
        have h' : f v = T.armAt (φ ⟨v, hvmem⟩).val 0
            (hSelf_zero (φ ⟨v, hvmem⟩).val (φ ⟨v, hvmem⟩).property) := by
          simpa [hveq, hzero] using h
        have hcardT : 0 < (T.armSet (φ ⟨v, hvmem⟩).val).card :=
          hSelf_zero (φ ⟨v, hvmem⟩).val (φ ⟨v, hvmem⟩).property
        exact h'.trans (T.armAt_zero_eq (φ ⟨v, hvmem⟩).property hcardT)
      rw [hp, hf_root, hfv_eq]
      exact (((T.mem_children _ T.root).mp (φ ⟨v, hvmem⟩).property).2).symm
    · have hv0 : v ≠ S.root := hv
      let u := S.rootChild v hv0
      have humem : u ∈ S.children S.root := S.rootChild_mem v hv0
      have hvarm : v ∈ S.armSet u :=
        (S.mem_armSet u v).mpr (S.rootChild_anc v hv0)
      have hvne_u : v ≠ u := by
        intro he
        have hpu : S.parent v = S.root := by
          rw [he]
          exact ((S.mem_children u S.root).mp humem).2
        exact hp hpu
      obtain ⟨hparm, hrankpar⟩ := S.arm_parent_rank hS111 humem hvarm hvne_u
      have hp0 : S.parent v ≠ S.root := hp
      have hparmRoot : S.parent v ∈ S.armSet u := hparm
      have huroot : S.rootChild (S.parent v) hp0 = u := by
        apply S.rootChild_eq (S.parent v) hp0 u humem
        exact (S.mem_armSet u _).mp hparmRoot
      let b := (φ ⟨u, humem⟩).val
      have hbchild : b ∈ T.children T.root := (φ ⟨u, humem⟩).property
      have hrTV : S.armRank u v < T.armLen b := by
        have h1 := hrank_lt hvarm
        have h2 := hφlen ⟨u, humem⟩
        change S.armRank u v < (S.armSet u).card at h1
        change (S.armSet u).card ≤ T.armLen b at h2
        omega
      have hrTP : S.armRank u (S.parent v) < T.armLen b := by
        have h1 := hrank_lt hparmRoot
        have h2 := hφlen ⟨u, humem⟩
        change S.armRank u (S.parent v) < (S.armSet u).card at h1
        change (S.armSet u).card ≤ T.armLen b at h2
        omega
      have hfv : f v = T.armAt b (S.armRank u v) hrTV := by
        have h := hf_nonroot v hv0
        simpa [u, b] using h
      have hfp : f (S.parent v) = T.armAt b (S.armRank u (S.parent v)) hrTP := by
        have h := hf_nonroot (S.parent v) hp0
        simpa [u, huroot, b] using h
      have hrpos : 1 ≤ S.armRank u v := by omega
      have hparent_at := T.armAt_parent_rank hT111 hbchild hrpos hrTV
      have hsub : S.armRank u v - 1 = S.armRank u (S.parent v) := by omega
      rw [hfp, hfv, hparent_at]
      have hcardprev : S.armRank u v - 1 < (T.armSet b).card := by
        unfold RootedTree.armLen at hrTV; omega
      have hmem1 := T.mem_armAt b (S.armRank u (S.parent v)) hrTP
      have hmem2 := T.mem_armAt b (S.armRank u v - 1) hcardprev
      have hrank1 : T.armRank b (T.armAt b (S.armRank u (S.parent v)) hrTP) =
          S.armRank u (S.parent v) := T.armRank_armAt b _ hrTP
      have hrank2 : T.armRank b (T.armAt b (S.armRank u v - 1) hcardprev) =
          S.armRank u v - 1 := T.armRank_armAt b _ hcardprev
      have hle1 : (T.armAt b (S.armRank u (S.parent v)) hrTP).val ≤
          (T.armAt b (S.armRank u v - 1) hcardprev).val :=
        (T.armRank_le_iff b hmem1 hmem2).mp (by rw [hrank1, hrank2]; omega)
      have hle2 : (T.armAt b (S.armRank u v - 1) hcardprev).val ≤
          (T.armAt b (S.armRank u (S.parent v)) hrTP).val :=
        (T.armRank_le_iff b hmem2 hmem1).mp (by rw [hrank1, hrank2]; omega)
      exact Fin.ext (Nat.le_antisymm hle1 hle2)
  exact embeds_of_parent_map f hf_inj hparent

end WeakTree3.RootedTree
