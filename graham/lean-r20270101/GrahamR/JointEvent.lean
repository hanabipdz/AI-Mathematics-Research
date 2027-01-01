import GrahamR.SingleEvent
import GrahamR.WalkSharedFace
import GrahamR.JointDirectCover

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Physical data for two sides of one event, sharing the same active grid. -/
structure JointEvent (H M l b n l' b' n' d : ℕ) where
  E : TailEmbedding (l+b) n
  E' : TailEmbedding (l'+b') n'
  r : Fin H → Vertex l
  r' : Fin H → Vertex l'
  rinj : Function.Injective r
  rinj' : Function.Injective r'
  u : Fin M → Vertex b
  u' : Fin M → Vertex b'
  uinj : Function.Injective u
  uinj' : Function.Injective u'
  chi : Vertex n → Vertex n → Bool
  chi' : Vertex n' → Vertex n' → Bool
  sym : SymColor chi
  sym' : SymColor chi'
  noRect : ¬ HasMonoRect chi
  noRect' : ¬ HasMonoRect chi'
  stable : E.Stable chi
  stable' : E'.Stable chi'
  A : BaseData
  B : BaseData
  act : Fin H → Fin M → Bool
  internal : ∀ h i, act h i = true → ∀ a c : Tail, a ≠ c →
    chi (E.point (joinWords (r h) (u i)) a) (E.point (joinWords (r h) (u i)) c) =
      baseColor A.g (diff a c)
  internal' : ∀ h i, act h i = true → ∀ a c : Tail, a ≠ c →
    chi' (E'.point (joinWords (r' h) (u' i)) a) (E'.point (joinWords (r' h) (u' i)) c) =
      baseColor B.g (diff a c)
  face : ∀ h h' i, h ≠ h' → act h i = true → act h' i = true →
    extractedProfile chi (E.layer (joinWords (r h) (u i)) (joinWords (r h') (u i))) 26 =
      !(extractedProfile chi' (E'.layer (joinWords (r' h) (u' i))
        (joinWords (r' h') (u' i))) 26)
  shared : ∀ h i j, act h i = true → act h j = true → i ≠ j →
    SharedFace
      (extractedProfile chi (E.layer (joinWords (r h) (u i)) (joinWords (r h) (u j))))
      (extractedProfile chi' (E'.layer (joinWords (r' h) (u' i)) (joinWords (r' h) (u' j))))
  cover : JointBracketCover A.g B.g A.compareMask B.compareMask SharedFace
  codeBound : cover.codes.card ≤ d
  dpos : 0 < d

namespace JointEvent
variable {H M l b n l' b' n' d : ℕ} (w : JointEvent H M l b n l' b' n' d)

def cross (h : Fin H) (i j : Fin M) : Profile :=
  extractedProfile w.chi (w.E.layer (joinWords (w.r h) (w.u i)) (joinWords (w.r h) (w.u j)))

def cross' (h : Fin H) (i j : Fin M) : Profile :=
  extractedProfile w.chi' (w.E'.layer (joinWords (w.r' h) (w.u' i)) (joinWords (w.r' h) (w.u' j)))

theorem cross_good (h : Fin H) (i j : Fin M) (hi : w.act h i = true)
    (hj : w.act h j = true) (hij : i ≠ j) : GoodProfile w.A.g (w.cross h i j) :=
  cross_profile_good w.E (w.r h) (w.u i) (w.u j) (w.uinj.ne hij) w.chi w.sym
    w.noRect w.stable w.A.g
    (fun s a c hac => by cases s <;> [exact w.internal h i hi a c hac; exact w.internal h j hj a c hac])

theorem cross_good' (h : Fin H) (i j : Fin M) (hi : w.act h i = true)
    (hj : w.act h j = true) (hij : i ≠ j) : GoodProfile w.B.g (w.cross' h i j) :=
  cross_profile_good w.E' (w.r' h) (w.u' i) (w.u' j) (w.uinj'.ne hij) w.chi' w.sym'
    w.noRect' w.stable' w.B.g
    (fun s a c hac => by cases s <;> [exact w.internal' h i hi a c hac; exact w.internal' h j hj a c hac])

def label (h : Fin H) (i j : Fin M) : Fin d :=
  if hh : w.act h i = true ∧ w.act h j = true ∧ i ≠ j then
    Fin.castLE w.codeBound (w.cover.label (w.cross h i j) (w.cross' h i j)
      (w.cross_good h i j hh.1 hh.2.1 hh.2.2) (w.cross_good' h i j hh.1 hh.2.1 hh.2.2)
      (w.shared h i j hh.1 hh.2.1 hh.2.2))
  else ⟨0,w.dpos⟩

theorem label_sound {h h' : Fin H} {i j : Fin M}
    (hi : w.act h i = true) (hj : w.act h j = true)
    (hi' : w.act h' i = true) (hj' : w.act h' j = true) (hij : i ≠ j)
    (he : w.label h i j = w.label h' i j) :
    (∀ k : Fin 27, w.A.compareMask.testBit k.val = true →
      (w.cover.picks _ _ (w.cross_good h i j hi hj hij) (w.cross_good' h i j hi hj hij)
        (w.shared h i j hi hj hij)).1.select true k =
      (w.cover.picks _ _ (w.cross_good h' i j hi' hj' hij) (w.cross_good' h' i j hi' hj' hij)
        (w.shared h' i j hi' hj' hij)).1.select true k) ∧
    (∀ k : Fin 27, w.B.compareMask.testBit k.val = true →
      (w.cover.picks _ _ (w.cross_good h i j hi hj hij) (w.cross_good' h i j hi hj hij)
        (w.shared h i j hi hj hij)).2.select true k =
      (w.cover.picks _ _ (w.cross_good h' i j hi' hj' hij) (w.cross_good' h' i j hi' hj' hij)
        (w.shared h' i j hi' hj' hij)).2.select true k) := by
  unfold label at he
  have h : w.act h i = true ∧ w.act h j = true ∧ i ≠ j := ⟨hi,hj,hij⟩
  have h' : w.act h' i = true ∧ w.act h' j = true ∧ i ≠ j := ⟨hi',hj',hij⟩
  rw [dif_pos h, dif_pos h'] at he
  exact w.cover.label_sound _ _ _ _ _ _ (Fin.castLE_injective _ he)

/-- Equal records on active pairs force the two rows to coincide. -/
theorem separates (ma mb : ℕ) (ha : LocalBound w.A true ma) (hb : LocalBound w.B true mb)
    (hm : w.A.compareMask < 2^27) (hm' : w.B.compareMask < 2^27)
    (t : ℕ) (ht : ma + mb < t)
    (s : Finset (Fin M)) (hs : s.card = t) (h h' : Fin H)
    (hh : ∀ i ∈ s, w.act h i = true) (hh' : ∀ i ∈ s, w.act h' i = true)
    (he : ∀ i ∈ s, ∀ j ∈ s, i < j → w.label h i j = w.label h' i j) : h = h' := by
  classical
  let e : Fin t ↪o Fin M := s.orderEmbOfFin hs
  have hmemb (i : Fin t) : e i ∈ s := by
    have : e i ∈ Set.range (s.orderEmbOfFin hs) := ⟨i,rfl⟩
    rwa [Finset.range_orderEmbOfFin] at this
  let X := {x : Fin H // ∀ i ∈ s, w.act x i = true}
  let r : X → Vertex l := fun x => w.r x.val
  let r' : X → Vertex l' := fun x => w.r' x.val
  let u : Fin t → Vertex b := fun i => w.u (e i)
  let u' : Fin t → Vertex b' := fun i => w.u' (e i)
  let p (x : X) (i j : Fin t) (hij : i < j) := w.cover.picks
    (w.cross x.val (e i) (e j)) (w.cross' x.val (e i) (e j))
    (w.cross_good x.val (e i) (e j) (x.property _ (hmemb i))
      (x.property _ (hmemb j)) (e.injective.ne (ne_of_lt hij)))
    (w.cross_good' x.val (e i) (e j) (x.property _ (hmemb i))
      (x.property _ (hmemb j)) (e.injective.ne (ne_of_lt hij)))
    (w.shared x.val (e i) (e j) (x.property _ (hmemb i))
      (x.property _ (hmemb j)) (e.injective.ne (ne_of_lt hij)))
  let br (x : X) (i j : Fin t) (hij : i < j) : ProfileBracket w.A.g
      (extractedProfile w.chi (w.E.layer (joinWords (r x) (u i)) (joinWords (r x) (u j)))) :=
    (p x i j hij).1
  let br' (x : X) (i j : Fin t) (hij : i < j) : ProfileBracket w.B.g
      (extractedProfile w.chi' (w.E'.layer (joinWords (r' x) (u' i)) (joinWords (r' x) (u' j)))) :=
    (p x i j hij).2
  let lab (x : X) (ij : PairIndex t) := w.label x.val (e ij.val.1) (e ij.val.2)
  have hi : ∀ x i (a c : Tail), a ≠ c →
      w.chi (w.E.point (joinWords (r x) (u i)) a) (w.E.point (joinWords (r x) (u i)) c) =
        baseColor w.A.g (diff a c) := fun x i a c hac =>
          w.internal x.val (e i) (x.property _ (hmemb i)) a c hac
  have hi' : ∀ x i (a c : Tail), a ≠ c →
      w.chi' (w.E'.point (joinWords (r' x) (u' i)) a) (w.E'.point (joinWords (r' x) (u' i)) c) =
        baseColor w.B.g (diff a c) := fun x i a c hac =>
          w.internal' x.val (e i) (x.property _ (hmemb i)) a c hac
  have hf : ∀ x y : X, x ≠ y → ∀ i,
      extractedProfile w.chi (w.E.layer (joinWords (r x) (u i)) (joinWords (r y) (u i))) 26 =
      !(extractedProfile w.chi' (w.E'.layer (joinWords (r' x) (u' i)) (joinWords (r' y) (u' i))) 26) :=
    fun x y hxy i => w.face x.val y.val (e i) (Subtype.coe_ne_coe.mpr hxy)
      (x.property _ (hmemb i)) (y.property _ (hmemb i))
  have hl : ∀ x y i j (hij : i < j), lab x ⟨(i,j),hij⟩ = lab y ⟨(i,j),hij⟩ →
      (∀ k : Fin 27, w.A.compareMask.testBit k.val = true →
        (br x i j hij).select true k = (br y i j hij).select true k) ∧
      (∀ k : Fin 27, w.B.compareMask.testBit k.val = true →
        (br' x i j hij).select true k = (br' y i j hij).select true k) := by
    intro x y i j hij he
    exact w.label_sound (x.property _ (hmemb i)) (x.property _ (hmemb j))
      (y.property _ (hmemb i)) (y.property _ (hmemb j)) (e.injective.ne (ne_of_lt hij)) he
  have hinj := joint_row_label_injective w.E w.E' r r' (w.rinj.comp Subtype.val_injective)
    (w.rinj'.comp Subtype.val_injective) u u' (w.uinj.comp e.injective) (w.uinj'.comp e.injective)
    w.chi w.chi' w.sym w.noRect w.stable w.sym' w.noRect' w.stable'
    w.A w.B ma mb ha hb ht hi hi' hf br br' lab hl hm hm'
  have heq : (⟨h,hh⟩ : X) = ⟨h',hh'⟩ := hinj (by
    funext ij
    exact he _ (hmemb _) _ (hmemb _) (e.lt_iff_lt.mpr ij.property))
  exact congrArg Subtype.val heq

end JointEvent
end
end GrahamR
