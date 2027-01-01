import GrahamR.PhysicalCover

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Physical data for one single-sided event in a rectangular layout. -/
structure SingleEvent (H M l b n d : ℕ) where
  E : TailEmbedding (l+b) n
  r : Fin H → Vertex l
  rinj : Function.Injective r
  u : Fin M → Vertex b
  uinj : Function.Injective u
  chi : Vertex n → Vertex n → Bool
  sym : SymColor chi
  noRect : ¬ HasMonoRect chi
  stable : E.Stable chi
  base : BaseData
  act : Fin H → Fin M → Bool
  internal : ∀ h i, act h i = true → ∀ a c : Tail, a ≠ c →
    chi (E.point (joinWords (r h) (u i)) a) (E.point (joinWords (r h) (u i)) c) =
      baseColor base.g (diff a c)
  cover : BracketCover base.g base.compareMask
  codeBound : cover.codes.card ≤ d
  dpos : 0 < d

namespace SingleEvent
variable {H M l b n d : ℕ} (w : SingleEvent H M l b n d)

def cross (h : Fin H) (i j : Fin M) : Profile :=
  extractedProfile w.chi (w.E.layer (joinWords (w.r h) (w.u i)) (joinWords (w.r h) (w.u j)))

theorem cross_good (h : Fin H) (i j : Fin M) (hi : w.act h i = true)
    (hj : w.act h j = true) (hij : i ≠ j) : GoodProfile w.base.g (w.cross h i j) :=
  cross_profile_good w.E (w.r h) (w.u i) (w.u j) (w.uinj.ne hij) w.chi w.sym
    w.noRect w.stable w.base.g
    (fun s a c hac => by cases s <;> [exact w.internal h i hi a c hac; exact w.internal h j hj a c hac])

/-- Inactive or diagonal pairs receive an arbitrary label. -/
def label (h : Fin H) (i j : Fin M) : Fin d :=
  if hh : w.act h i = true ∧ w.act h j = true ∧ i ≠ j then
    Fin.castLE w.codeBound (w.cover.label (w.cross h i j) (w.cross_good h i j hh.1 hh.2.1 hh.2.2))
  else ⟨0,w.dpos⟩

theorem label_sound {h h' : Fin H} {i j : Fin M}
    (hi : w.act h i = true) (hj : w.act h j = true)
    (hi' : w.act h' i = true) (hj' : w.act h' j = true) (hij : i ≠ j)
    (he : w.label h i j = w.label h' i j) :
    (w.cover.pick (w.cross h i j) (w.cross_good h i j hi hj hij)).code w.base.compareMask =
      (w.cover.pick (w.cross h' i j) (w.cross_good h' i j hi' hj' hij)).code w.base.compareMask := by
  unfold label at he
  have h : w.act h i = true ∧ w.act h j = true ∧ i ≠ j := ⟨hi,hj,hij⟩
  have h' : w.act h' i = true ∧ w.act h' j = true ∧ i ≠ j := ⟨hi',hj',hij⟩
  rw [dif_pos h, dif_pos h'] at he
  apply w.cover.label_sound
  exact Fin.castLE_injective _ he

/-- Equal records on active pairs force the two rows to coincide. -/
theorem separates (m : Bool → ℕ) (hb : ∀ e, LocalBound w.base e (m e))
    (hm : w.base.compareMask < 2^27) (t : ℕ) (ht : m false + m true < t)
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
  let u : Fin t → Vertex b := fun i => w.u (e i)
  let br (x : X) (i j : Fin t) (hij : i < j) : ProfileBracket w.base.g
      (extractedProfile w.chi (w.E.layer (joinWords (r x) (u i)) (joinWords (r x) (u j)))) :=
    w.cover.pick _ (w.cross_good x.val (e i) (e j) (x.property _ (hmemb i))
      (x.property _ (hmemb j)) (e.injective.ne (ne_of_lt hij)))
  let lab (x : X) (ij : PairIndex t) := w.label x.val (e ij.val.1) (e ij.val.2)
  have hi : ∀ x i (a c : Tail), a ≠ c →
      w.chi (w.E.point (joinWords (r x) (u i)) a) (w.E.point (joinWords (r x) (u i)) c) =
        baseColor w.base.g (diff a c) := fun x i a c hac =>
          w.internal x.val (e i) (x.property _ (hmemb i)) a c hac
  have hl : ∀ x y i j (hij : i < j), lab x ⟨(i,j),hij⟩ = lab y ⟨(i,j),hij⟩ →
      (br x i j hij).code w.base.compareMask = (br y i j hij).code w.base.compareMask := by
    intro x y i j hij he
    exact w.label_sound (x.property _ (hmemb i)) (x.property _ (hmemb j))
      (y.property _ (hmemb i)) (y.property _ (hmemb j)) (e.injective.ne (ne_of_lt hij)) he
  have hinj := single_row_label_injective w.E r (w.rinj.comp Subtype.val_injective)
    u (w.uinj.comp e.injective) w.chi w.sym w.noRect w.stable w.base m hb ht hi br lab hl hm
  have heq : (⟨h,hh⟩ : X) = ⟨h',hh'⟩ := hinj (by
    funext ij
    exact he _ (hmemb _) _ (hmemb _) (e.lt_iff_lt.mpr ij.property))
  exact congrArg Subtype.val heq

end SingleEvent
end
end GrahamR
