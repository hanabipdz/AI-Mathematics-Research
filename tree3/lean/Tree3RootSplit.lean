import Tree3ShortBranches

/-! Two limbs below a root. Each limb consists of a chain, with
possibly two chains branching below its last vertex. -/
set_option maxHeartbeats 5000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

inductive Segment where
  | head | left | right
  deriving DecidableEq, Repr

namespace Segment
def before : Segment → Segment → Prop
  | .head, .left | .head, .right => True
  | _, _ => False
end Segment

structure Limb (T : RootedTree) where
  H : Finset (Fin T.n)
  L : Finset (Fin T.n)
  R : Finset (Fin T.n)
  chainH : ∀ u ∈ H, ∀ v ∈ H, (Ancestor T u v ↔ u.val ≤ v.val)
  chainL : ∀ u ∈ L, ∀ v ∈ L, (Ancestor T u v ↔ u.val ≤ v.val)
  chainR : ∀ u ∈ R, ∀ v ∈ R, (Ancestor T u v ↔ u.val ≤ v.val)
  toL : ∀ u ∈ H, ∀ v ∈ L, Ancestor T u v ∧ u ≠ v
  toR : ∀ u ∈ H, ∀ v ∈ R, Ancestor T u v ∧ u ≠ v
  cross : ∀ u ∈ L, ∀ v ∈ R, T.Incomp u v
  supportL : L.Nonempty → H.Nonempty
  supportR : R.Nonempty → H.Nonempty

namespace Limb
variable {T : RootedTree}

def part (P : Limb T) : Segment → Finset (Fin T.n)
  | .head => P.H
  | .left => P.L
  | .right => P.R

def all (P : Limb T) : Finset (Fin T.n) := P.H ∪ P.L ∪ P.R

theorem mem_all (P : Limb T) (u : Fin T.n) :
    u ∈ P.all ↔ ∃ i, u ∈ P.part i := by
  classical
  simp only [all,Finset.mem_union]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨.head,h⟩
    · exact ⟨.left,h⟩
    · exact ⟨.right,h⟩
  · rintro ⟨i,hi⟩
    cases i with
    | head => exact Or.inl (Or.inl hi)
    | left => exact Or.inl (Or.inr hi)
    | right => exact Or.inr hi

theorem part_chain (P : Limb T) (i : Segment) (u v : Fin T.n)
    (hu : u ∈ P.part i) (hv : v ∈ P.part i) :
    Ancestor T u v ↔ u.val ≤ v.val := by
  cases i with
  | head => exact P.chainH u hu v hv
  | left => exact P.chainL u hu v hv
  | right => exact P.chainR u hu v hv

theorem part_disjoint (P : Limb T) (i j : Segment) (hn : i ≠ j)
    (u : Fin T.n) (hi : u ∈ P.part i) (hj : u ∈ P.part j) : False := by
  cases i <;> cases j <;> simp [part] at hi hj
  all_goals try exact hn rfl
  · exact (P.toL u hi u hj).2 rfl
  · exact (P.toR u hi u hj).2 rfl
  · exact (P.toL u hj u hi).2 rfl
  · exact (P.cross u hi u hj).1 (T.ancestor_refl _)
  · exact (P.toR u hj u hi).2 rfl
  · exact (P.cross u hj u hi).2 (T.ancestor_refl _)

theorem no_reverse {u v : Fin T.n} (h : Ancestor T u v ∧ u ≠ v) :
    ¬ Ancestor T v u := fun hv => h.2 (T.ancestor_antisymm h.1 hv)

theorem part_cross (P : Limb T) (i j : Segment) (hn : i ≠ j)
    (u v : Fin T.n) (hu : u ∈ P.part i) (hv : v ∈ P.part j) :
    Ancestor T u v ↔ Segment.before i j := by
  cases i <;> cases j <;> simp only [part] at hu hv
  all_goals try exact False.elim (hn rfl)
  · exact iff_true_intro (P.toL u hu v hv).1
  · exact iff_true_intro (P.toR u hu v hv).1
  · exact iff_false_intro (Limb.no_reverse (P.toL v hv u hu))
  · exact iff_false_intro (P.cross u hu v hv).1
  · exact iff_false_intro (Limb.no_reverse (P.toR v hv u hu))
  · exact iff_false_intro (P.cross v hv u hu).2

theorem part_support (P : Limb T) (i : Segment)
    (hi : (P.part i).Nonempty) : P.H.Nonempty := by
  cases i with
  | head => exact hi
  | left => exact P.supportL hi
  | right => exact P.supportR hi

noncomputable def ofSpoke {k : Nat} (P : Spoke T k) : Limb T where
  H := {P.w}
  L := P.L
  R := P.R
  chainH := by
    intro u hu v hv
    simp only [Finset.mem_singleton] at hu hv
    subst u; subst v
    exact iff_of_true (T.ancestor_refl _) le_rfl
  chainL := P.chainL
  chainR := P.chainR
  toL := by
    intro u hu v hv
    have he := Finset.mem_singleton.mp hu
    subst u
    exact ⟨(P.belowL v hv).1,(P.belowL v hv).2⟩
  toR := by
    intro u hu v hv
    have he := Finset.mem_singleton.mp hu
    subst u
    exact ⟨(P.belowR v hv).1,(P.belowR v hv).2⟩
  cross := P.cross
  supportL := by intro _; exact ⟨_,Finset.mem_singleton_self _⟩
  supportR := by intro _; exact ⟨_,Finset.mem_singleton_self _⟩

noncomputable def ofChain (C : Finset (Fin T.n))
    (hc : ∀ u ∈ C, ∀ v ∈ C, (Ancestor T u v ↔ u.val ≤ v.val)) : Limb T where
  H := C
  L := ∅
  R := ∅
  chainH := hc
  chainL := by simp
  chainR := by simp
  toL := by simp
  toR := by simp
  cross := by simp
  supportL := by simp
  supportR := by simp

end Limb

abbrev SplitPart := Option (Bool × Segment)

def splitBefore : SplitPart → SplitPart → Prop
  | none, some _ => True
  | some (b,i), some (c,j) => b = c ∧ Segment.before i j
  | _, _ => False

structure RootSplit (T : RootedTree) where
  A : Limb T
  B : Limb T
  cover : ∀ u, u = T.root ∨ u ∈ A.all ∨ u ∈ B.all
  nonrootA : ∀ u ∈ A.all, u ≠ T.root
  nonrootB : ∀ u ∈ B.all, u ≠ T.root
  cross : ∀ u ∈ A.all, ∀ v ∈ B.all, T.Incomp u v

namespace RootSplit
variable {S T : RootedTree}

def part (P : RootSplit T) : SplitPart → Finset (Fin T.n)
  | none => {T.root}
  | some (false,i) => P.A.part i
  | some (true,i) => P.B.part i

theorem mem_left (P : RootSplit T) (i : Segment) {u : Fin T.n}
    (hu : u ∈ P.A.part i) : u ∈ P.A.all :=
  (P.A.mem_all _).mpr ⟨i,hu⟩

theorem mem_right (P : RootSplit T) (i : Segment) {u : Fin T.n}
    (hu : u ∈ P.B.part i) : u ∈ P.B.all :=
  (P.B.mem_all _).mpr ⟨i,hu⟩

theorem part_cover (P : RootSplit T) (u : Fin T.n) : ∃ i, u ∈ P.part i := by
  rcases P.cover u with h|h|h
  · exact ⟨none,by simpa [part] using h⟩
  · obtain ⟨i,hi⟩ := (P.A.mem_all u).mp h
    exact ⟨some (false,i),hi⟩
  · obtain ⟨i,hi⟩ := (P.B.mem_all u).mp h
    exact ⟨some (true,i),hi⟩

theorem part_disjoint (P : RootSplit T) (i j : SplitPart) (hn : i ≠ j)
    (u : Fin T.n) (hi : u ∈ P.part i) (hj : u ∈ P.part j) : False := by
  rcases i with _|⟨b,i⟩ <;> rcases j with _|⟨c,j⟩
  · exact hn rfl
  · have he : u = T.root := Finset.mem_singleton.mp hi
    cases c
    · exact P.nonrootA u (P.mem_left j hj) he
    · exact P.nonrootB u (P.mem_right j hj) he
  · have he : u = T.root := Finset.mem_singleton.mp hj
    cases b
    · exact P.nonrootA u (P.mem_left i hi) he
    · exact P.nonrootB u (P.mem_right i hi) he
  · cases b <;> cases c
    · exact P.A.part_disjoint i j (fun he => hn (by rw [he])) u hi hj
    · exact (P.cross u (P.mem_left i hi) u (P.mem_right j hj)).1 (T.ancestor_refl _)
    · exact (P.cross u (P.mem_left j hj) u (P.mem_right i hi)).2 (T.ancestor_refl _)
    · exact P.B.part_disjoint i j (fun he => hn (by rw [he])) u hi hj

theorem part_chain (P : RootSplit T) (i : SplitPart) (u v : Fin T.n)
    (hu : u ∈ P.part i) (hv : v ∈ P.part i) :
    Ancestor T u v ↔ u.val ≤ v.val := by
  rcases i with _|⟨b,i⟩
  · have hu' : u = T.root := Finset.mem_singleton.mp hu
    have hv' : v = T.root := Finset.mem_singleton.mp hv
    subst u; subst v
    exact iff_of_true (T.ancestor_refl _) le_rfl
  · cases b
    · exact P.A.part_chain i u v hu hv
    · exact P.B.part_chain i u v hu hv

theorem part_cross (P : RootSplit T) (i j : SplitPart) (hn : i ≠ j)
    (u v : Fin T.n) (hu : u ∈ P.part i) (hv : v ∈ P.part j) :
    Ancestor T u v ↔ splitBefore i j := by
  rcases i with _|⟨b,i⟩ <;> rcases j with _|⟨c,j⟩
  · exact False.elim (hn rfl)
  · have he : u = T.root := Finset.mem_singleton.mp hu
    subst u
    exact iff_true_intro (T.root_ancestor _)
  · have he : v = T.root := Finset.mem_singleton.mp hv
    subst v
    have hn' : u ≠ T.root := by
      cases b
      · exact P.nonrootA u (P.mem_left i hu)
      · exact P.nonrootB u (P.mem_right i hu)
    exact iff_false_intro (fun h => hn' (T.ancestor_antisymm h (T.root_ancestor _)))
  · cases b <;> cases c
    · simpa [splitBefore] using P.A.part_cross i j
        (fun he => hn (by rw [he])) u v hu hv
    · simpa [splitBefore] using iff_false_intro (P.cross u (P.mem_left i hu) v (P.mem_right j hv)).1
    · simpa [splitBefore] using iff_false_intro (P.cross v (P.mem_left j hv) u (P.mem_right i hu)).2
    · simpa [splitBefore] using P.B.part_cross i j
        (fun he => hn (by rw [he])) u v hu hv

theorem size_eq (P : RootSplit T) :
    T.n = 1 + (P.A.H.card+P.A.L.card+P.A.R.card) +
      (P.B.H.card+P.B.L.card+P.B.R.card) := by
  classical
  have limb_size (L : Limb T) : L.all.card = L.H.card+L.L.card+L.R.card := by
    have d₁ : Disjoint L.H L.L := Finset.disjoint_left.mpr (by
      intro u hu hv; exact (L.toL u hu u hv).2 rfl)
    have d₂ : Disjoint (L.H ∪ L.L) L.R := Finset.disjoint_left.mpr (by
      intro u hu hv
      rcases Finset.mem_union.mp hu with hu|hu
      · exact (L.toR u hu u hv).2 rfl
      · exact (L.cross u hu u hv).1 (T.ancestor_refl _))
    simp only [Limb.all,Finset.card_union_of_disjoint d₂,
      Finset.card_union_of_disjoint d₁]
  have d : Disjoint P.A.all P.B.all := Finset.disjoint_left.mpr (by
    intro u hu hv; exact (P.cross u hu u hv).1 (T.ancestor_refl _))
  have dr : T.root ∉ P.A.all ∪ P.B.all := by
    intro hh
    rcases Finset.mem_union.mp hh with hh|hh
    · exact P.nonrootA _ hh rfl
    · exact P.nonrootB _ hh rfl
  have he : insert T.root (P.A.all ∪ P.B.all) = Finset.univ := by
    ext u
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_univ,iff_true]
    exact P.cover u
  have hh := congrArg Finset.card he
  rw [Finset.card_insert_of_notMem dr,Finset.card_union_of_disjoint d,
    limb_size,limb_size,Finset.card_univ,Fintype.card_fin] at hh
  omega

noncomputable def layout (P : RootSplit T) : ChainLayout T SplitPart splitBefore where
  tag u := Classical.choose (P.part_cover u)
  same := by
    intro u v he
    have hu := Classical.choose_spec (P.part_cover u)
    have hv := Classical.choose_spec (P.part_cover v)
    exact P.part_chain _ u v hu (by rw [he]; exact hv)
  diff := by
    intro u v he
    exact P.part_cross _ _ he u v (Classical.choose_spec (P.part_cover u))
      (Classical.choose_spec (P.part_cover v))

theorem layout_tag_eq (P : RootSplit T) (u : Fin T.n) (i : SplitPart) :
    P.layout.tag u = i ↔ u ∈ P.part i := by
  constructor
  · intro he
    rw [← he]
    exact Classical.choose_spec (P.part_cover u)
  · intro hi
    by_contra hn
    exact P.part_disjoint _ _ hn u (Classical.choose_spec (P.part_cover u)) hi

theorem layout_fiber (P : RootSplit T) (i : SplitPart) :
    P.layout.fiber i = P.part i := by
  classical
  ext u
  rw [ChainLayout.mem_fiber, P.layout_tag_eq]

theorem layout_down (P : RootSplit T) : P.layout.Down := by
  intro i j hn hr hj
  rw [P.layout_fiber] at hj ⊢
  rcases i with _|⟨b,i⟩ <;> rcases j with _|⟨c,j⟩
  · exact False.elim (hn rfl)
  · exact ⟨T.root,Finset.mem_singleton_self _⟩
  · exact False.elim hr
  · change b = c ∧ Segment.before i j at hr
    obtain ⟨rfl,hij⟩ := hr
    have hi : i = .head := by
      cases i <;> cases j <;> simp [Segment.before] at hij ⊢
    subst i
    cases b
    · exact P.A.part_support j hj
    · exact P.B.part_support j hj

theorem embeds_of_counts (P : RootSplit S) (Q : RootSplit T)
    (ah : P.A.H.card ≤ Q.A.H.card) (al : P.A.L.card ≤ Q.A.L.card)
    (ar : P.A.R.card ≤ Q.A.R.card) (bh : P.B.H.card ≤ Q.B.H.card)
    (bl : P.B.L.card ≤ Q.B.L.card) (br : P.B.R.card ≤ Q.B.R.card) :
    Embeds S T := by
  classical
  apply P.layout.embeds_of_counts Q.layout _ P.layout_down
  intro i
  rw [P.layout_fiber,Q.layout_fiber]
  rcases i with _|⟨b,i⟩
  · exact le_rfl
  · cases b <;> cases i
    · exact ah
    · exact al
    · exact ar
    · exact bh
    · exact bl
    · exact br

end RootSplit
end WeakTree3.RootedTree
