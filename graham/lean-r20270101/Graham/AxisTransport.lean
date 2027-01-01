import Graham.LocalBounds

set_option maxRecDepth 100000
noncomputable section
namespace Graham

structure Axes where
  perm : Fin 3 → Fin 3
  flip : Fin 3 → Bool
  deriving Inhabited

def axisVertex (z : Axes) {k : ℕ} (v : Vertex (3+k)) : Vertex (3+k) :=
  Fin.append (fun i => v (Fin.castAdd k (z.perm i)) ^^ z.flip i)
    (fun j => v (Fin.natAdd 3 j))

def axisDir (z : Axes) (d : Direction) : Direction :=
  fun i => if z.flip i then -(d (z.perm i)) else d (z.perm i)

def axisIndex (z : Axes) (i : Fin 27) : Fin 27 :=
  let j := dirIndex (axisDir z (tailDirs.getD i.val 0))
  if h : j < 27 then ⟨j,h⟩ else 26

def axisProfile (z : Axes) (x : Profile) : Profile := fun i => x (axisIndex z i)

def axisKey (z : Axes) (rawMask : ℕ) : EdgeKey → EdgeKey
  | .internal d => .internal (normal (axisDir z d))
  | .horizontal d s => .horizontal (axisDir z d) s
  | .slice d s => .slice (axisDir z d) (if maskHas rawMask (axisDir z d) then false else s)
  | .diagonal p q u v => .diagonal p q
      (fun i => if z.flip i then v (z.perm i) else u (z.perm i))
      (fun i => if z.flip i then u (z.perm i) else v (z.perm i))

abbrev ColorSource := Bool ⊕ Fin 27

def directionSource (d : Direction) : ColorSource :=
  let j := dirIndex d
  if h : j < 27 then .inr ⟨j,h⟩ else .inl false

def colorSource (g : ℕ) (a b : Vertex 4) : ColorSource :=
  if a 3 = b 3 then .inl (baseColor g (diff (tailOf (by decide) a) (tailOf (by decide) b)))
  else if a 3 = false then
    directionSource (diff (tailOf (by decide) a) (tailOf (by decide) b))
  else directionSource (diff (tailOf (by decide) b) (tailOf (by decide) a))

def sourceEval (x : Profile) : ColorSource → Bool
  | .inl b => b
  | .inr i => x i

def sourceMap (z : Axes) : ColorSource → ColorSource
  | .inl b => .inl b
  | .inr i => .inr (axisIndex z i)

theorem color4_source (g : ℕ) (x : Profile) (a b : Vertex 4) :
    color4 g x a b = sourceEval x (colorSource g a b) := by
  unfold color4 colorSource
  split
  · rfl
  · split <;> simp [directionSource, sourceEval, profileBit] <;> split <;> rfl

theorem sourceEval_map (z : Axes) (x : Profile) (s : ColorSource) :
    sourceEval x (sourceMap z s) = sourceEval (axisProfile z x) s := by
  cases s <;> rfl

private theorem bitZ_xor (a b c d e : Bool)
    (h : bitZ a + bitZ b = bitZ c + bitZ d) :
    bitZ (a ^^ e) + bitZ (b ^^ e) = bitZ (c ^^ e) + bitZ (d ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    simp_all [bitZ]

theorem axisVertex_injective (z : Axes) {k : ℕ} (hp : Function.Surjective z.perm) :
    Function.Injective (axisVertex z (k := k)) := by
  intro a b h
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    obtain ⟨t,ht⟩ := hp j
    have hh := congrFun h (Fin.castAdd k t)
    simp only [axisVertex, Fin.append_left, ht] at hh
    have : a (Fin.castAdd k j) = b (Fin.castAdd k j) := by
      cases ha : a (Fin.castAdd k j) <;> cases hb : b (Fin.castAdd k j) <;>
        cases hf : z.flip t <;> simp_all
    exact this
  · intro j
    simpa only [axisVertex, Fin.append_right] using congrFun h (Fin.natAdd 3 j)

theorem axisVertex_rect (z : Axes) {k : ℕ} (hp : Function.Surjective z.perm)
    {a b c d : Vertex (3+k)} (h : Rect a b c d) :
    Rect (axisVertex z a) (axisVertex z b) (axisVertex z c) (axisVertex z d) := by
  have hi := axisVertex_injective z (k := k) hp
  refine ⟨hi.ne h.1,hi.ne h.2.1,hi.ne h.2.2.1,hi.ne h.2.2.2.1,
    hi.ne h.2.2.2.2.1,hi.ne h.2.2.2.2.2.1,?_⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [axisVertex, Fin.append_left] using
      bitZ_xor _ _ _ _ (z.flip j) (h.2.2.2.2.2.2 (Fin.castAdd k (z.perm j)))
  · intro j
    simpa only [axisVertex, Fin.append_right] using h.2.2.2.2.2.2 (Fin.natAdd 3 j)

/-- Finite checks for a signed permutation between the two source conventions. -/
structure AxisValid (g m g' m' : ℕ) (z : Axes) : Prop where
  surj : Function.Surjective z.perm
  zero : axisIndex z 26 = 26
  colors : ∀ a b : Vertex 4,
    colorSource g' (axisVertex z (k := 1) a) (axisVertex z (k := 1) b) = sourceMap z (colorSource g a b)
  keys : ∀ a b : Vertex 5,
    key5 m' (axisVertex z (k := 2) a) (axisVertex z (k := 2) b) = axisKey z m' (key5 m a b)
  bases : ∀ i : Fin 13, ∃ j : Fin 13,
    axisKey z m' (.internal (baseDirs.getD i.val 0)) =
      .internal (baseDirs.getD j.val 0) ∧ baseBit g' j.val = baseBit g i.val
  horizontal : ∀ i : Fin 27, ∀ s : Bool,
    axisKey z m' (.horizontal (tailDirs.getD i.val 0) s) =
      .horizontal (tailDirs.getD (axisIndex z i).val 0) s

def AxisChecks (g m g' m' : ℕ) (z : Axes) : Prop :=
  Function.Surjective z.perm ∧ axisIndex z 26 = 26 ∧
  (∀ a b : Vertex 4,
    colorSource g' (axisVertex z (k := 1) a) (axisVertex z (k := 1) b) =
      sourceMap z (colorSource g a b)) ∧
  (∀ a b : Vertex 5,
    key5 m' (axisVertex z (k := 2) a) (axisVertex z (k := 2) b) = axisKey z m' (key5 m a b)) ∧
  (∀ i : Fin 13, ∃ j : Fin 13,
    axisKey z m' (.internal (baseDirs.getD i.val 0)) = .internal (baseDirs.getD j.val 0) ∧
      baseBit g' j.val = baseBit g i.val) ∧
  (∀ i : Fin 27, ∀ s : Bool,
    axisKey z m' (.horizontal (tailDirs.getD i.val 0) s) =
      .horizontal (tailDirs.getD (axisIndex z i).val 0) s)

instance axisChecksDecidable (g m g' m' : ℕ) (z : Axes) :
    Decidable (AxisChecks g m g' m' z) := by
  unfold AxisChecks
  infer_instance

theorem axisValid_of_checks {g m g' m' : ℕ} {z : Axes}
    (h : AxisChecks g m g' m' z) : AxisValid g m g' m' z :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem axis_color4 {g m g' m' : ℕ} {z : Axes} (h : AxisValid g m g' m' z)
    (x : Profile) (a b : Vertex 4) :
    color4 g (axisProfile z x) a b = color4 g' x (axisVertex z (k := 1) a) (axisVertex z (k := 1) b) := by
  rw [color4_source, color4_source, h.colors, sourceEval_map]

theorem axis_good {g m g' m' : ℕ} {z : Axes} (h : AxisValid g m g' m' z)
    {x : Profile} (hx : GoodProfile g' x) : GoodProfile g (axisProfile z x) := by
  intro a b c d hr hm
  apply hx (axisVertex z (k := 1) a) (axisVertex z (k := 1) b)
    (axisVertex z (k := 1) c) (axisVertex z (k := 1) d) (axisVertex_rect z h.surj hr)
  simpa only [Mono, axis_color4 h] using hm

theorem axis_local {g m g' m' : ℕ} {z : Axes} (h : AxisValid g m g' m' z)
    {f : EdgeKey → Bool} (hf : Local5 g' m' f) :
    Local5 g m (f ∘ axisKey z m') := by
  constructor
  · intro i
    obtain ⟨j,hj,hb⟩ := h.bases i
    exact (congrArg f hj).trans ((hf.1 j).trans hb)
  · intro a b c d hr hm
    apply hf.2 (axisVertex z (k := 2) a) (axisVertex z (k := 2) b)
      (axisVertex z (k := 2) c) (axisVertex z (k := 2) d) (axisVertex_rect z h.surj hr)
    simpa only [Mono, color5, Function.comp_apply, ← h.keys] using hm

theorem axis_horizontal {g m g' m' : ℕ} {z : Axes} (h : AxisValid g m g' m' z)
    (f : EdgeKey → Bool) (s : Bool) :
    horizontalProfile (f ∘ axisKey z m') s = axisProfile z (horizontalProfile f s) := by
  funext i
  exact congrArg f (h.horizontal i s)

theorem localBound_axis {a b : BaseData} {e : Bool} {n : ℕ} {z : Axes}
    (h : AxisValid b.g b.compareMask a.g a.compareMask z)
    (hb : LocalBound b e n) : LocalBound a e n := by
  apply localBound_pullback (axisProfile z)
  · intro x hx
    exact axis_good h hx
  · intro x y hxy
    obtain ⟨f,hf,h0,h1⟩ := hxy
    exact ⟨_,axis_local h hf,
      (axis_horizontal h f false).trans (congrArg (axisProfile z) h0),
      (axis_horizontal h f true).trans (congrArg (axisProfile z) h1)⟩
  · intro x
    exact congrArg x h.zero
  · exact hb

end Graham
