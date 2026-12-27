import Tree3RemainingWitnesses
import Tree3BoundTools

/-! Spiders: trees with no nonroot branching vertex. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
namespace WeakTree3.RootedTree

noncomputable def armSet (T : RootedTree) (u : Fin T.n) : Finset (Fin T.n) :=
  Finset.univ.filter (fun v => Ancestor T u v)

theorem mem_armSet (T : RootedTree) (u v : Fin T.n) :
    v ∈ T.armSet u ↔ Ancestor T u v := by
  classical
  simp [armSet]

noncomputable def armLen (T : RootedTree) (u : Fin T.n) : Nat := (T.armSet u).card

theorem armSet_chain (T : RootedTree)
    (h111 : ¬ Embeds (Shape.fork 1 1 1).tree T) {u : Fin T.n}
    (hu : u ∈ T.children T.root) {v w : Fin T.n}
    (hv : v ∈ T.armSet u) (hw : w ∈ T.armSet u) :
    Ancestor T v w ↔ v.val ≤ w.val := by
  have hu0 : u ≠ T.root := ((T.mem_children u T.root).mp hu).1
  have hav := (T.mem_armSet u v).mp hv
  have haw := (T.mem_armSet u w).mp hw
  rcases T.descendants_comparable_of_noF111 h111 hu0 hav haw with h|h
  · exact ⟨fun _ => T.ancestor_le h, fun _ => h⟩
  · constructor
    · exact T.ancestor_le
    · intro hle
      have h2 := T.ancestor_le h
      have he : v = w := Fin.ext (Nat.le_antisymm hle h2)
      rw [he]
      exact T.ancestor_refl w

theorem root_child_exists_unique (T : RootedTree) {v : Fin T.n} (hv : v ≠ T.root) :
    ∃! u : Fin T.n, u ∈ T.children T.root ∧ Ancestor T u v := by
  classical
  obtain ⟨u, hu, huv⟩ := T.child_on_path (T.root_ancestor v) (Ne.symm hv)
  refine ⟨u, ⟨hu, huv⟩, ?_⟩
  rintro w ⟨hw, hwv⟩
  by_contra hne
  obtain ⟨hw0, hwp⟩ := (T.mem_children w T.root).mp hw
  obtain ⟨hu0, hup⟩ := (T.mem_children u T.root).mp hu
  have hl : IsLCA T T.root w u := by
    simpa only [hwp, hup] using T.siblings_lca (hwp.trans hup.symm) hne
  have hic := proper_lca_incomp hl (Ne.symm hw0) (Ne.symm hu0)
  rcases T.common_ancestors_comparable hwv huv with h|h
  · exact hic.1 h
  · exact hic.2 h

noncomputable def rootChild (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root) : Fin T.n :=
  Classical.choose (T.root_child_exists_unique hv)

theorem rootChild_mem (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root) :
    T.rootChild v hv ∈ T.children T.root :=
  (Classical.choose_spec (T.root_child_exists_unique hv)).1.1

theorem rootChild_anc (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root) :
    Ancestor T (T.rootChild v hv) v :=
  (Classical.choose_spec (T.root_child_exists_unique hv)).1.2

theorem rootChild_eq (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root)
    (u : Fin T.n) (hu : u ∈ T.children T.root) (hanc : Ancestor T u v) :
    T.rootChild v hv = u := by
  have h := (Classical.choose_spec (T.root_child_exists_unique hv)).2 u ⟨hu, hanc⟩
  exact h

theorem lca_root_of_distinct_rootChildren (T : RootedTree) {u w a b : Fin T.n}
    (hu : u ∈ T.children T.root) (hw : w ∈ T.children T.root) (hne : u ≠ w)
    (hau : Ancestor T u a) (hbw : Ancestor T w b) :
    IsLCA T T.root a b := by
  classical
  refine ⟨T.root_ancestor a, T.root_ancestor b, ?_⟩
  intro z hza hzb
  by_contra hz
  have hz0 : z ≠ T.root := hz
  have ha0 : a ≠ T.root := by
    intro he
    exact hz0 (T.ancestor_antisymm (he ▸ hza) (T.root_ancestor z))
  have hb0 : b ≠ T.root := by
    intro he
    exact hz0 (T.ancestor_antisymm (he ▸ hzb) (T.root_ancestor z))
  have hza' : T.rootChild a ha0 = T.rootChild z hz0 := by
    apply T.rootChild_eq a ha0 (T.rootChild z hz0) (T.rootChild_mem z hz0)
    exact T.ancestor_trans (T.rootChild_anc z hz0) hza
  have hzb' : T.rootChild b hb0 = T.rootChild z hz0 := by
    apply T.rootChild_eq b hb0 (T.rootChild z hz0) (T.rootChild_mem z hz0)
    exact T.ancestor_trans (T.rootChild_anc z hz0) hzb
  have hua : T.rootChild a ha0 = u := T.rootChild_eq a ha0 u hu hau
  have hwb : T.rootChild b hb0 = w := T.rootChild_eq b hb0 w hw hbw
  rw [← hua, ← hwb, hza', hzb'] at hne
  exact hne rfl

/-- If root arms can be matched with nondecreasing sizes, the source embeds. -/
theorem embeds_of_arm_match {S T : RootedTree}
    (hS111 : ¬ Embeds (Shape.fork 1 1 1).tree S)
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (φ : ↥(S.children S.root) → ↥(T.children T.root))
    (hφinj : Function.Injective φ)
    (hlen : ∀ a, (S.armSet a.val).card ≤ (T.armSet (φ a).val).card) :
    Embeds S T := by
  classical
  let X := S.children S.root
  let Y := T.children T.root
  have hex : ∀ (v : Fin S.n), v ≠ S.root → ∃ u : ↥X, v ∈ S.armSet u.val := by
    intro v hv
    obtain ⟨u, hu, hanc⟩ := T := S; exact ⟨⟨S.rootChild v hv, S.rootChild_mem v hv⟩,
      (S.mem_armSet _ v).mpr (S.rootChild_anc v hv)⟩
  let armRank : (u : Fin S.n) → (v : Fin S.n) → v ∈ S.armSet u → Nat := fun u v hv =>
    (((S.armSet u).orderIsoOfFin rfl).symm ⟨v, hv⟩).val
  let targetAt : (b : Fin T.n) → (r : Nat) → r < (T.armSet b).card → Fin T.n := fun b r hr =>
    (((T.armSet b).orderIsoOfFin rfl) ⟨r, hr⟩).val
  have targetAt_mem : ∀ b r hr, targetAt b r hr ∈ T.armSet b := by
    intro b r hr
    exact (((T.armSet b).orderIsoOfFin rfl) ⟨r, hr⟩).property
  let f : Fin S.n → Fin T.n := fun v =>
    if hv : v = S.root then T.root
    else
      let u : ↥X := Classical.choose (hex v hv)
      let hvu : v ∈ S.armSet u.val := (Classical.choose_spec (hex v hv))
      let r := armRank u.val v hvu
      have hr : r < (T.armSet (φ u).val).card := lt_of_lt_of_le
        ((((S.armSet u.val).orderIsoOfFin rfl).symm ⟨v, hvu⟩).isLt) (hlen u)
      targetAt (φ u).val r hr
  have f_root : f S.root = T.root := by simp [f]
  have f_arm : ∀ (u : ↥X) (v : Fin S.n) (hv : v ∈ S.armSet u.val),
      f v = targetAt (φ u).val (armRank u.val v hv)
        (lt_of_lt_of_le ((((S.armSet u.val).orderIsoOfFin rfl).symm ⟨v, hv⟩).isLt) (hlen u)) := by
    intro u v hv
    have hvroot : v ≠ S.root := by
      intro he
      have hanc := (S.mem_armSet u.val v).mp hv
      rw [he] at hanc
      have : u.val = S.root := S.ancestor_antisymm hanc (S.root_ancestor u.val)
      exact ((S.mem_children u.val S.root).mp u.property).1 this
    have hch : Classical.choose (hex v hvroot) = u := by
      apply Subtype.ext
      have hspec := Classical.choose_spec (hex v hvroot)
      have hmem := S.rootChild_mem v hvroot
      have hanc := S.rootChild_anc v hvroot
      have heq : S.rootChild v hvroot = u.val :=
        S.rootChild_eq v hvroot u.val u.property ((S.mem_armSet u.val v).mp hv)
      have hchoose : (Classical.choose (hex v hvroot)).val = S.rootChild v hvroot := by
        -- both are the unique root child ancestor of v
        apply S.rootChild_eq v hvroot _ hmem ?_
        exact (S.mem_armSet _ v).mp hspec
      exact hchoose.trans heq
    simp only [f, dif_neg hvroot]
    -- rewrite the chosen arm
    have hch' : (⟨Classical.choose (hex v hvroot),
        (Classical.choose_spec (hex v hvroot)).symm.trans rfl⟩ : ↥X) = u := hch
    -- avoid dependent rewriting: both sides are targetAt with equal arm value
    cases hch
    rfl
  have f_mem_arm : ∀ (u : ↥X) (v : Fin S.n) (hv : v ∈ S.armSet u.val),
      f v ∈ T.armSet (φ u).val := by
    intro u v hv
    rw [f_arm u v hv]
    exact targetAt_mem _ _ _
  -- rank order in a chain
  have rank_le_iff : ∀ (u : ↥X) (v w : Fin S.n) (hv : v ∈ S.armSet u.val)
      (hw : w ∈ S.armSet u.val),
      armRank u.val v hv ≤ armRank u.val w hw ↔ v.val ≤ w.val := by
    intro u v w hv hw
    dsimp only [armRank]
    constructor
    · intro hle
      have h1 := ((S.armSet u.val).orderIsoOfFin rfl).le_iff_le.mp hle
      exact h1
    · intro hle
      exact ((S.armSet u.val).orderIsoOfFin rfl).le_iff_le.mpr hle
  have ftarget_rank : ∀ (b : Fin T.n) (r s : Nat) (hr : r < (T.armSet b).card)
      (hs : s < (T.armSet b).card),
      targetAt b r hr = targetAt b s hs ↔ r ≤ s := by
    intro b r s hr hs
    dsimp only [targetAt]
    constructor
    · intro he
      have h1 : (((T.armSet b).orderIsoOfFin rfl) ⟨r, hr⟩) =
          (((T.armSet b).orderIsoOfFin rfl) ⟨s, hs⟩) := Subtype.ext he
      have h2 := ((T.armSet b).orderIsoOfFin rfl).injective h1
      exact congrArg Fin.val h2 |>.le_of_eq
    · intro hle
      have h1 := ((T.armSet b).orderIsoOfFin rfl).le_iff_le.mpr hle
      exact congrArg Subtype.val h1
  have f_rank_arm : ∀ (u : ↥X) (v : Fin S.n) (hv : v ∈ S.armSet u.val),
      armRank (φ u).val (f v) (f_mem_arm u v hv) = armRank u.val v hv := by
    intro u v hv
    rw [f_arm u v hv]
    dsimp only [armRank, targetAt]
    have hx := ((T.armSet (φ u).val).orderIsoOfFin rfl).symm_apply_apply
      ⟨armRank u.val v hv, lt_of_lt_of_le
        ((((S.armSet u.val).orderIsoOfFin rfl).symm ⟨v, hv⟩).isLt) (hlen u)⟩
    exact congrArg Fin.val hx
  -- injectivity
  have f_inj : Function.Injective f := by
    intro v w he
    by_cases hv : v = S.root <;> by_cases hw : w = S.root
    · exact hv.trans hw.symm
    · rw [hv, f_root] at he
      have hmem := f_mem_arm (Classical.choose (hex w hw)) w (Classical.choose_spec (hex w hw))
      have hanc := (T.mem_armSet _ _).mp (he ▸ f_mem_arm _ w _)
      have := T.ancestor_antisymm hanc (T.root_ancestor _)
      exact False.elim (hw (by
        have hc := Classical.choose_spec (hex w hw)
        -- root is in armSet of root child, impossible since root child nonroot
        have hmemroot : T.root ∈ T.armSet (φ (Classical.choose (hex w hw))).val := he ▸ hmem
        have hanc2 := (T.mem_armSet _ _).mp hmemroot
        have hne := ((T.mem_children _ T.root).mp (φ (Classical.choose (hex w hw))).property).1
        exact hne (T.ancestor_antisymm hanc2 (T.root_ancestor _))))
    · rw [hw, f_root] at he
      have hmem := f_mem_arm (Classical.choose (hex v hv)) v (Classical.choose_spec (hex v hv))
      have hmemroot : T.root ∈ T.armSet (φ (Classical.choose (hex v hv))).val := he.symm ▸ hmem
      have hanc2 := (T.mem_armSet _ _).mp hmemroot
      have hne := ((T.mem_children _ T.root).mp (φ (Classical.choose (hex v hv))).property).1
      exact False.elim (hv (by exact T.ancestor_antisymm hanc2 (T.root_ancestor _) ▸ hne rfl))
    · have hvroot : v ≠ S.root := hv
      have hwroot : w ≠ S.root := hw
      let uv : ↥X := Classical.choose (hex v hvroot)
      let uw : ↥X := Classical.choose (hex w hwroot)
      have hmemv : v ∈ S.armSet uv.val := Classical.choose_spec (hex v hvroot)
      have hmemw : w ∈ S.armSet uw.val := Classical.choose_spec (hex w hwroot)
      have heq_arm : φ uv = φ uw := by
        have hvT := f_mem_arm uv v hmemv
        have hwT := f_mem_arm uw w hmemw
        rw [← he] at hvT
        have hmem : f w ∈ T.armSet (φ uv).val := hvT
        have hanc1 := (T.mem_armSet _ _).mp hmem
        have hanc2 := (T.mem_armSet _ _).mp hwT
        have ha1 : T.rootChild (f w)
            (by intro hroot; exact ((T.mem_children _ T.root).mp (φ uv).property).1
              (T.ancestor_antisymm ((T.mem_armSet _ _).mp hmem ▸ T.root_ancestor _) (T.root_ancestor _)) ▸ rfl) = (φ uv).val := by
          apply T.rootChild_eq _ _ (φ uv).val (φ uv).property hanc1
        have ha2 : T.rootChild (f w)
            (by intro hroot; exact ((T.mem_children _ T.root).mp (φ uw).property).1
              (T.ancestor_antisymm ((T.mem_armSet _ _).mp hwT ▸ T.root_ancestor _) (T.root_ancestor _)) ▸ rfl) = (φ uw).val := by
          apply T.rootChild_eq _ _ (φ uw).val (φ uw).property hanc2
        -- use uniqueness directly instead
        have huniq := (T.root_child_exists_unique (v := f w) (by
          intro hroot
          have := (T.mem_armSet _ _).mp hwT
          have hchild := ((T.mem_children _ T.root).mp (φ uw).property).1
          exact hchild (T.ancestor_antisymm (by rw [hroot] at this; exact this) (T.root_ancestor _)))).2
        have h1 : (φ uv).val = (φ uw).val := by
          -- both are root children ancestors of f w
          have hrootmem1 : f w ∈ T.armSet (φ uv).val := hmem
          have hrootmem2 : f w ∈ T.armSet (φ uw).val := hwT
          -- root child of f w equals both
          have hfw_root : f w ≠ T.root := by
            intro hroot
            have := (T.mem_armSet _ _).mp hrootmem2
            have hchild := ((T.mem_children _ T.root).mp (φ uw).property).1
            exact hchild (T.ancestor_antisymm (by rw [hroot] at this; exact this) (T.root_ancestor _))
          have e1 := T.rootChild_eq (f w) hfw_root (φ uv).val (φ uv).property ((T.mem_armSet _ _).mp hrootmem1)
          have e2 := T.rootChild_eq (f w) hfw_root (φ uw).val (φ uw).property ((T.mem_armSet _ _).mp hrootmem2)
          exact e1.symm.trans e2
        exact Subtype.ext h1
      have huv : uv = uw := hφinj heq_arm
      -- same source arm; equal ranks
      have hvm : v ∈ S.armSet uw.val := huv ▸ hmemv
      have hfr : f v = f w := he
      rw [f_arm uv v hmemv, f_arm uw w hmemw, huv] at hfr
      have hrank_eq := (ftarget_rank (φ uw).val _ _ _ _).mp hfr
      have hrank2 := (ftarget_rank (φ uw).val _ _ _ _).mpr hrank_eq
      have hr_v : armRank (φ uw).val (f v) (f_mem_arm uw v hvm) = armRank uw.val v hvm := by
        have := f_rank_arm uw v hvm
        rw [← huv] at this
        simpa using this
      have hr_w := f_rank_arm uw w hmemw
      have hreq : armRank uw.val v hvm = armRank uw.val w hmemw := by
        rw [← hr_v, ← hr_w]
        rw [hfr]
      have := (rank_le_iff uw v w hvm hmemw).mp (le_of_eq hreq)
      have := (rank_le_iff uw w v hmemw hvm).mp (le_of_eq hreq.symm)
      exact Fin.ext (Nat.le_antisymm this (rank_le_iff uw w v hmemw hvm |>.mp (le_of_eq hreq.symm)))
  -- ancestor preservation
  have fans : ∀ v w : Fin S.n, Ancestor S v w → Ancestor T (f v) (f w) := by
    intro v w hvw
    by_cases hv : v = S.root
    · rw [hv, f_root]
      exact T.root_ancestor _
    by_cases hw : w = S.root
    · rw [hw] at hvw
      have heq : v = S.root := S.ancestor_antisymm hvw (S.root_ancestor v)
      exact False.elim (hv heq)
    let uv : ↥X := Classical.choose (hex v hv)
    let uw : ↥X := Classical.choose (hex w hw)
    have hmemv : v ∈ S.armSet uv.val := Classical.choose_spec (hex v hv)
    have hmemw : w ∈ S.armSet uw.val := Classical.choose_spec (hex w hw)
    have huvw : uv = uw := by
      by_contra hne
      have ha : Ancestor S (S.rootChild v hv) v := S.rootChild_anc v hv
      have hb : Ancestor S (S.rootChild w hw) w := S.rootChild_anc w hw
      have h1 : S.rootChild v hv = uv.val := by
        exact S.rootChild_eq v hv uv.val uv.property ((S.mem_armSet _ v).mp hmemv)
      have h2 : S.rootChild w hw = uw.val := by
        exact S.rootChild_eq w hw uw.val uw.property ((S.mem_armSet _ w).mp hmemw)
      have hne' : uv.val ≠ uw.val := fun h => hne (Subtype.ext h)
      have hcw := S.rootChild_anc w hw
      have hanc_vw : Ancestor S (uv.val) w := (S.ancestor_trans ha hvw)
      -- root child of w is uv, contradicting unique root child uw
      have := S.rootChild_eq w hw uv.val uv.property hanc_vw
      exact hne' (this.symm.trans h2.symm ▸ rfl) -- placeholder
    -- same arm
    have hmemw' : w ∈ S.armSet uv.val := by simpa [huvw] using hmemw
    have hle : v.val ≤ w.val := S.ancestor_le hvw
    have hrk : armRank uv.val v hmemv ≤ armRank uv.val w hmemw' :=
      (rank_le_iff uv v w hmemv hmemw').mpr hle
    have hfwmem : f w ∈ T.armSet (φ uv).val := f_mem_arm uv w hmemw'
    have htv := targetAt_mem (φ uv).val _ (lt_of_lt_of_le
      ((((S.armSet uv.val).orderIsoOfFin rfl).symm ⟨v, hmemv⟩).isLt) (hlen uv))
    rw [f_arm uv v hmemv, f_arm uv w hmemw']
    -- use chain order in target arm
    have hanc := (T.armSet_chain hT111 (φ uv).property (targetAt_mem _ _ _) hfwmem).mpr ?_
    · exact hanc
    · exact (ftarget_rank (φ uv).val _ _ _ _).mpr hrk
  -- LCA preservation for incomparable pairs
  have flca : ∀ w u v : Fin S.n, IsLCA S w u v → S.Incomp u v →
      IsLCA T (f w) (f u) (f v) := by
    intro w u v hl hn
    have hwroot : w = S.root := by
      obtain ⟨hwu, hwv, hmax⟩ := hl
      have hu_root : u ≠ S.root := by
        intro he; subst u
        exact hn.1 (S.root_ancestor v)
      have hv_root : v ≠ S.root := by
        intro he; subst v
        exact hn.2 (S.root_ancestor u)
      let uu : ↥X := Classical.choose (hex u hu_root)
      let vv : ↥X := Classical.choose (hex v hv_root)
      have hum : u ∈ S.armSet uu.val := Classical.choose_spec (hex u hu_root)
      have hvm : v ∈ S.armSet vv.val := Classical.choose_spec (hex v hv_root)
      have huval : S.rootChild u hu_root = uu.val :=
        S.rootChild_eq u hu_root uu.val uu.property ((S.mem_armSet _ u).mp hum)
      have hvval : S.rootChild v hv_root = vv.val :=
        S.rootChild_eq v hv_root vv.val vv.property ((S.mem_armSet _ v).mp hvm)
      have huv_ne : uu.val ≠ vv.val := by
        intro he
        have hmem : v ∈ S.armSet uu.val := by
          have : vv.val = uu.val := he.symm
          simpa [this] using hvm
        rcases (S.armSet_chain hS111 uu.property hum hmem).mp (by
          rcases (S.armSet_chain hS111 uu.property hum hmem)) with h|h
        -- simpler: comparable in same arm contradicts Incomp
        all_goals
          first
          | exact False.elim (hn.1 (by
              rcases S.descendants_comparable_of_noF111 hS111
                ((S.mem_children _ _).mp uu.property).1
                ((S.mem_armSet _ _).mp hum) ((S.mem_armSet _ _).mp hmem) with h|h
              · exact h
              · exact hn.2 h))
          | exact False.elim (by
              rcases S.descendants_comparable_of_noF111 hS111
                ((S.mem_children _ _).mp uu.property).1
                ((S.mem_armSet _ _).mp hum) ((S.mem_armSet _ _).mp hmem) with h|h
              · exact hn.1 h
              · exact hn.2 h)
      -- common ancestor w of u,v must be root since root children differ
      have hwle : Ancestor S w u := hwu
      -- rootChild u is ancestor of u; w ancestor of u, so w comparable with rootChild u
      rcases S.common_ancestors_comparable hwle (by rw [huval]; exact S.rootChild_anc u hu_root) with h|h
      · -- w ancestor of rootChild u; similarly rootChild v; possible only if w=root?
        by_cases hw0 : w = S.root
        · exact hw0
        · -- w nonroot has rootChild c ancestor w; c ancestor both root children → equal
          have hc_mem := S.rootChild_mem w hw0
          have hc_anc := S.rootChild_anc w hw0
          have hlin1 : Ancestor S (S.rootChild w hw0) (uu.val) := S.ancestor_trans hc_anc h
          have hlin2 : S.rootChild w hw0 = uu.val :=
            S.rootChild_eq u hu_root (S.rootChild w hw0) hc_mem (S.ancestor_trans hlin1 (by rw [huval]; exact S.rootChild_anc u hu_root))
          -- need h2 from w ancestor v too: w ancestor u? h gives w anc rootChild u; w also ancestor v via hwv and rootChild v.
          rcases S.common_ancestors_comparable hwv (by rw [hvval]; exact S.rootChild_anc v hv_root) with h2|h2
          · have hlin2' : Ancestor S (S.rootChild w hw0) vv.val := S.ancestor_trans hc_anc h2
            have h2eq : S.rootChild w hw0 = vv.val :=
              S.rootChild_eq v hv_root (S.rootChild w hw0) hc_mem (S.ancestor_trans hlin2' (by rw [hvval]; exact S.rootChild_anc v hv_root))
            exact False.elim (huv_ne (hlin2.symm.trans h2eq))
          · -- v ancestor w ancestor u, so v ancestor u contradict Incomp
            have : Ancestor S v w := by
              exact S.ancestor_trans (by rw [← hvval]; exact S.rootChild_anc v hv_root) h2
            exact False.elim (hn.1 (S.ancestor_trans this hwle))
      · -- rootChild u ancestor w; w ancestor v ⇒ rootChild u ancestor v, so by chain in arm? rootChild v = rootChild u
        have hcu_v : Ancestor S uu.val v := S.ancestor_trans h hwv
        have := S.rootChild_eq v hv_root uu.val uu.property hcu_v
        exact False.elim (huv_ne (this.symm.trans hvval.symm))
    subst w
    -- w = root; u,v nonroot in distinct arms
    have hu_root : u ≠ S.root := by
      intro he; subst u
      exact hn.1 (S.root_ancestor v)
    have hv_root : v ≠ S.root := by
      intro he; subst v
      exact hn.2 (S.root_ancestor u)
    let uu : ↥X := Classical.choose (hex u hu_root)
    let vv : ↥X := Classical.choose (hex v hv_root)
    have hum : u ∈ S.armSet uu.val := Classical.choose_spec (hex u hu_root)
    have hvm : v ∈ S.armSet vv.val := Classical.choose_spec (hex v hv_root)
    have huv_ne : uu.val ≠ vv.val := by
      intro he
      have hmemv' : v ∈ S.armSet uu.val := by simpa [he] using hvm
      rcases S.descendants_comparable_of_noF111 hS111 ((S.mem_children _ _).mp uu.property).1
        ((S.mem_armSet _ _).mp hum) ((S.mem_armSet _ _).mp hmemv') with h|h
      · exact hn.1 h
      · exact hn.2 h
    have huvT_ne : (φ uu).val ≠ (φ vv).val := by
      intro he
      exact huv_ne (congrArg Subtype.val (hφinj (Subtype.ext he)))
    have hanc_u : Ancestor S uu.val u := S.rootChild_anc u hu_root
    have hanc_v : Ancestor S vv.val v := S.rootChild_anc v hv_root
    have hanc_u' : Ancestor S uu.val u := by
      have := S.rootChild_eq u hu_root uu.val uu.property ((S.mem_armSet _ _).mp hum)
      rw [← this]; exact S.rootChild_anc u hu_root
    have hanc_v' : Ancestor S vv.val v := by
      have := S.rootChild_eq v hv_root vv.val vv.property ((S.mem_armSet _ _).mp hvm)
      rw [← this]; exact S.rootChild_anc v hv_root
    have hlca := S.lca_root_of_distinct_rootChildren uu.property vv.property huv_ne hanc_u' hanc_v'
    have hw_eq_root : uu.val ≠ vv.val := huv_ne
    have : w = S.root := by
      -- original w was lca; substitute root? Actually we already subst w -> w = S.root? Wait subst w needs w = S.root proven; we proved hwroot above; after subst w yes.
      rfl
    -- use target lca
    have hfam := S.rootChild_eq u hu_root uu.val uu.property ((S.mem_armSet _ _).mp hum)
    have hfamv := S.rootChild_eq v hv_root vv.val vv.property ((S.mem_armSet _ _).mp hvm)
    have ht_lca : IsLCA T T.root (f u) (f v) := by
      apply T.lca_root_of_distinct_rootChildren (φ uu).property (φ vv).property huvT_ne
      · rw [← f_arm uu u hum]
        exact (T.mem_armSet _ _).mp (f_mem_arm uu u hum)
      · rw [← f_arm vv v hvm]
        exact (T.mem_armSet _ _).mp (f_mem_arm vv v hvm)
    need exact by rw [f_root]; exact ht_lca
  -- finish
  apply embeds_of_order_and_incomp f f_inj fans flca

end WeakTree3.RootedTree
