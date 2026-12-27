import Tree3RemainingWitnesses

/-! Chain blocks in a rooted tree. A block can be stretched at its
upper end. Comparisons between different blocks are described by a fixed
relation on their labels. -/
set_option maxHeartbeats 5000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

structure ChainLayout (T : RootedTree) (ι : Type) (r : ι → ι → Prop) where
  tag : Fin T.n → ι
  same : ∀ u v, tag u = tag v → (Ancestor T u v ↔ u.val ≤ v.val)
  diff : ∀ u v, tag u ≠ tag v → (Ancestor T u v ↔ r (tag u) (tag v))

namespace ChainLayout
variable {S T : RootedTree} {ι : Type} [DecidableEq ι] {r : ι → ι → Prop}

noncomputable def fiber (P : ChainLayout S ι r) (i : ι) : Finset (Fin S.n) :=
  Finset.univ.filter (fun u => P.tag u = i)

theorem mem_fiber (P : ChainLayout S ι r) (i : ι) (u : Fin S.n) :
    u ∈ P.fiber i ↔ P.tag u = i := by
  classical
  simp [fiber]

-- The occupied labels are closed under taking ancestors in the label
-- relation. This is only required of the source layout.
def Down (P : ChainLayout S ι r) : Prop :=
  ∀ i j, i ≠ j → r i j → (P.fiber j).Nonempty → (P.fiber i).Nonempty

noncomputable def mapVertex (P : ChainLayout S ι r) (Q : ChainLayout T ι r)
    (h : ∀ i, (P.fiber i).card ≤ (Q.fiber i).card) (u : Fin S.n) : Fin T.n :=
  (blockMap (P.fiber (P.tag u)) (Q.fiber (P.tag u)) (h _) 
    ⟨u,(P.mem_fiber _ _).mpr rfl⟩).val

theorem mapVertex_at (P : ChainLayout S ι r) (Q : ChainLayout T ι r)
    (h : ∀ i, (P.fiber i).card ≤ (Q.fiber i).card)
    (i : ι) (u : Fin S.n) (hu : u ∈ P.fiber i) :
    P.mapVertex Q h u = (blockMap (P.fiber i) (Q.fiber i) (h i) ⟨u,hu⟩).val := by
  have he := (P.mem_fiber i u).mp hu
  subst i
  rfl

theorem mapVertex_tag (P : ChainLayout S ι r) (Q : ChainLayout T ι r)
    (h : ∀ i, (P.fiber i).card ≤ (Q.fiber i).card) (u : Fin S.n) :
    Q.tag (P.mapVertex Q h u) = P.tag u := by
  exact (Q.mem_fiber _ _).mp
    (blockMap (P.fiber _) (Q.fiber _) (h _)
      ⟨u,(P.mem_fiber _ _).mpr rfl⟩).property

theorem mapVertex_le (P : ChainLayout S ι r) (Q : ChainLayout T ι r)
    (h : ∀ i, (P.fiber i).card ≤ (Q.fiber i).card)
    (u v : Fin S.n) (he : P.tag u = P.tag v) :
    (P.mapVertex Q h u).val ≤ (P.mapVertex Q h v).val ↔ u.val ≤ v.val := by
  have hu : u ∈ P.fiber (P.tag v) := (P.mem_fiber _ _).mpr he
  have hv : v ∈ P.fiber (P.tag v) := (P.mem_fiber _ _).mpr rfl
  rw [P.mapVertex_at Q h _ u hu,P.mapVertex_at Q h _ v hv]
  exact blockMap_le_iff _ _ (h _) ⟨u,hu⟩ ⟨v,hv⟩

-- A right-aligned block map sends the last point of a block to the last
-- point of the corresponding block.
theorem mapVertex_top (P : ChainLayout S ι r) (Q : ChainLayout T ι r)
    (h : ∀ i, (P.fiber i).card ≤ (Q.fiber i).card)
    (w : Fin S.n) (ht : ∀ a, P.tag a = P.tag w → a.val ≤ w.val)
    (z : Fin T.n) (hz : Q.tag z = P.tag w) :
    z.val ≤ (P.mapVertex Q h w).val := by
  classical
  let i := P.tag w
  have hw : w ∈ P.fiber i := (P.mem_fiber _ _).mpr rfl
  have hz' : z ∈ Q.fiber i := (Q.mem_fiber _ _).mpr hz
  have htop := rankIn_top (P.fiber i) w hw
    (fun a ha => ht a ((P.mem_fiber _ _).mp ha))
  let y := blockMap (P.fiber i) (Q.fiber i) (h i) ⟨w,hw⟩
  have hy : rankIn (Q.fiber i) y.val y.property =
      (Q.fiber i).card - (P.fiber i).card + rankIn (P.fiber i) w hw := by
    unfold rankIn
    have hcard := h i
    have hlt := rankIn_lt (P.fiber i) w hw
    have hk : (Q.fiber i).card - (P.fiber i).card + rankIn (P.fiber i) w hw <
        (Q.fiber i).card := by omega
    have hsub : (⟨y.val, y.property⟩ : ↥(Q.fiber i)) =
        (Q.fiber i).orderIsoOfFin rfl
          ⟨(Q.fiber i).card - (P.fiber i).card + rankIn (P.fiber i) w hw, hk⟩ := by
      apply Subtype.ext
      simp only [y, blockMap]
    rw [hsub]
    have hx := ((Q.fiber i).orderIsoOfFin rfl).symm_apply_apply
      ⟨(Q.fiber i).card - (P.fiber i).card + rankIn (P.fiber i) w hw, hk⟩
    exact congrArg Fin.val hx
  have hzlt := rankIn_lt (Q.fiber i) z hz'
  have hh := (rankIn_le_iff (Q.fiber i) z y.val hz' y.property).mp
    (show rankIn (Q.fiber i) z hz' ≤ rankIn (Q.fiber i) y.val y.property by
      rw [hy]
      have hp := rankIn_lt (P.fiber i) w hw
      have hc := h i
      omega)
  rw [P.mapVertex_at Q h i w hw]
  exact hh

theorem embeds_of_counts (P : ChainLayout S ι r) (Q : ChainLayout T ι r)
    (h : ∀ i, (P.fiber i).card ≤ (Q.fiber i).card) (hd : P.Down) :
    Embeds S T := by
  classical
  let f := P.mapVertex Q h
  have ft (u) : Q.tag (f u) = P.tag u := P.mapVertex_tag Q h u
  have ha (u v) : Ancestor S u v ↔ Ancestor T (f u) (f v) := by
    by_cases he : P.tag u = P.tag v
    · have he' : Q.tag (f u) = Q.tag (f v) := by rw [ft,ft,he]
      rw [P.same u v he,Q.same _ _ he']
      exact (P.mapVertex_le Q h u v he).symm
    · have he' : Q.tag (f u) ≠ Q.tag (f v) := by simpa only [ft] using he
      rw [P.diff u v he,Q.diff _ _ he',ft,ft]
  have hi : Function.Injective f := by
    intro u v he
    apply S.ancestor_antisymm
    · apply (ha u v).mpr
      rw [he]
      exact T.ancestor_refl _
    · apply (ha v u).mpr
      rw [he]
      exact T.ancestor_refl _
  apply embeds_of_order_and_incomp f hi (fun u v => (ha u v).mp)
  intro w u v hw hn
  have huv : P.tag u ≠ P.tag v := by
    intro he
    rcases le_total u.val v.val with hle|hle
    · exact hn.1 ((P.same u v he).mpr hle)
    · exact hn.2 ((P.same v u he.symm).mpr hle)
  have hwu : P.tag w ≠ P.tag u := by
    intro he
    have h' : P.tag w ≠ P.tag v := fun hh => huv (he.symm.trans hh)
    exact hn.1 ((P.diff u v huv).mpr (by
      rw [← he]
      exact (P.diff w v h').mp hw.2.1))
  have hwv : P.tag w ≠ P.tag v := by
    intro he
    have h' : P.tag w ≠ P.tag u := fun hh => huv (hh.symm.trans he)
    exact hn.2 ((P.diff v u huv.symm).mpr (by
      rw [← he]
      exact (P.diff w u h').mp hw.1))
  have htop (a : Fin S.n) (he : P.tag a = P.tag w) : a.val ≤ w.val := by
    have h1 : Ancestor S a u := (P.diff a u (fun hh => hwu (he.symm.trans hh))).mpr
      (by rw [he]; exact (P.diff w u hwu).mp hw.1)
    have h2 : Ancestor S a v := (P.diff a v (fun hh => hwv (he.symm.trans hh))).mpr
      (by rw [he]; exact (P.diff w v hwv).mp hw.2.1)
    exact S.ancestor_le (hw.2.2 a h1 h2)
  refine ⟨(ha _ _).mp hw.1,(ha _ _).mp hw.2.1,?_⟩
  intro z hzu hzv
  by_cases he : Q.tag z = P.tag w
  · exact (Q.same z (f w) (by rw [ft]; exact he)).mpr
      (P.mapVertex_top Q h w htop z he)
  have hzu' : Q.tag z ≠ P.tag u := by
    intro he'
    have hn' : Q.tag z ≠ Q.tag (f v) := by rw [ft,he']; exact huv
    have hr := (Q.diff z (f v) hn').mp hzv
    rw [he',ft] at hr
    exact hn.1 ((P.diff u v huv).mpr hr)
  have hzv' : Q.tag z ≠ P.tag v := by
    intro he'
    have hn' : Q.tag z ≠ Q.tag (f u) := by rw [ft,he']; exact huv.symm
    have hr := (Q.diff z (f u) hn').mp hzu
    rw [he',ft] at hr
    exact hn.2 ((P.diff v u huv.symm).mpr hr)
  have hr : r (Q.tag z) (P.tag u) := by
    have hh := (Q.diff z (f u) (by simpa only [ft] using hzu')).mp hzu
    simpa only [ft] using hh
  obtain ⟨a,ha'⟩ := hd _ _ hzu' hr
    (show (P.fiber (P.tag u)).Nonempty from ⟨u,(P.mem_fiber _ _).mpr rfl⟩)
  have hat : P.tag a = Q.tag z := (P.mem_fiber _ _).mp ha'
  have hau : Ancestor S a u := (P.diff a u (hat.trans_ne hzu')).mpr
    (by rw [hat]; exact hr)
  have hav : Ancestor S a v := (P.diff a v (hat.trans_ne hzv')).mpr (by
    rw [hat]
    have hh := (Q.diff z (f v) (by simpa only [ft] using hzv')).mp hzv
    simpa only [ft] using hh)
  have haw := hw.2.2 a hau hav
  exact (Q.diff z (f w) (by rw [ft]; exact he)).mpr
    (by
      have hh := (P.diff a w (by rw [hat]; exact he)).mp haw
      simpa only [hat,ft] using hh)

end ChainLayout
end WeakTree3.RootedTree
