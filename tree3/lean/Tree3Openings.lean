import Tree3QPrefix

/-!
Finite opening reductions for weak tree(3).

A parent-numbered tree on n vertices is represented by a function
which chooses a strictly smaller parent for every nonroot vertex.
The finite checks below range over these parent codes. They are
separate from the unbounded suffix arguments.
-/

namespace WeakTree3
namespace Openings

abbrev ParentCode (n : Nat) := (i : Fin n) → Fin (max 1 i.val)

def fromCode (n : Nat) (hn : 0 < n) (p : ParentCode n) : RootedTree where
  n := n
  nonempty := hn
  parent := fun i => ⟨(p i).val, by
    have h := (p i).isLt
    have hi := i.isLt
    omega⟩
  root_fixed := by
    intro i hi
    apply Fin.ext
    have h := (p i).isLt
    change (p i).val = i.val
    omega
  decreases := by
    intro i hi
    have h := (p i).isLt
    change (p i).val < i.val
    omega

def codeOf (T : RootedTree) : ParentCode T.n := fun i =>
  ⟨(T.parent i).val, by
    by_cases hi : i.val = 0
    · have h := congrArg Fin.val (T.root_fixed i hi)
      omega
    · have h := T.decreases i hi
      omega⟩

theorem fromCode_codeOf (T : RootedTree) :
    fromCode T.n T.nonempty (codeOf T) = T := by
  cases T
  rfl

-- The bounded version is decidable by finite search. The equivalence
-- to the project's original definition is proved below.
def BAnc (T : RootedTree) (u v : Fin T.n) : Prop :=
  ∃ k : Fin (T.n+1), (T.parent^[k.val]) v = u

instance (T : RootedTree) (u v : Fin T.n) : Decidable (BAnc T u v) := by
  unfold BAnc
  infer_instance

def BLca (T : RootedTree) (w u v : Fin T.n) : Prop :=
  BAnc T w u ∧ BAnc T w v ∧
    ∀ z : Fin T.n, BAnc T z u → BAnc T z v → BAnc T z w

instance (T : RootedTree) (w u v : Fin T.n) : Decidable (BLca T w u v) := by
  unfold BLca
  infer_instance

def BEmb (S T : RootedTree) : Prop :=
  ∃ f : Fin S.n → Fin T.n, Function.Injective f ∧
    ∀ w u v, BLca S w u v → BLca T (f w) (f u) (f v)

instance (S T : RootedTree) : Decidable (BEmb S T) := by
  unfold BEmb Function.Injective
  infer_instance

theorem banc_iff (T : RootedTree) (u v : Fin T.n) :
    BAnc T u v ↔ Ancestor T u v := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k.val,by have := k.isLt; omega,hk⟩
  · rintro ⟨k,hk,he⟩
    exact ⟨⟨k,by omega⟩,he⟩

theorem blca_iff (T : RootedTree) (w u v : Fin T.n) :
    BLca T w u v ↔ IsLCA T w u v := by
  simp only [BLca,banc_iff,IsLCA]

theorem bemb_iff (S T : RootedTree) : BEmb S T ↔ Embeds S T := by
  constructor
  · rintro ⟨f,hi,hf⟩
    exact ⟨f,hi,fun w u v h =>
      (blca_iff T _ _ _).mp (hf w u v ((blca_iff S _ _ _).mpr h))⟩
  · rintro ⟨f,hi,hf⟩
    exact ⟨f,hi,fun w u v h =>
      (blca_iff T _ _ _).mpr (hf w u v ((blca_iff S _ _ _).mp h))⟩

def FirstCheck (n : Nat) (hn : 0 < n) : Prop :=
  ∀ p : ParentCode n,
    BEmb (fromCode n hn p) (Shape.path 3).tree ∨
    BEmb (fromCode n hn p) (Shape.fork 1 1 1).tree ∨
    BEmb (fromCode n hn p) (Shape.fork 0 2 1).tree ∨
    BEmb (fromCode n hn p) Shape.star3.tree

theorem firstCheck_small (n : Nat) (hn : 0 < n) (h : n ≤ 4) :
    FirstCheck n hn := by
  interval_cases n <;> unfold FirstCheck <;> native_decide +revert

-- Every possible first tree is contained in one of the four
-- four-vertex patterns.
theorem first_expansion (T : RootedTree) (h : T.n ≤ 4) :
    Embeds T (Shape.path 3).tree ∨
    Embeds T (Shape.fork 1 1 1).tree ∨
    Embeds T (Shape.fork 0 2 1).tree ∨
    Embeds T Shape.star3.tree := by
  have hc := firstCheck_small T.n T.nonempty h (codeOf T)
  rw [fromCode_codeOf] at hc
  simpa only [bemb_iff] using hc

def SecondCheck (n : Nat) (hn : 0 < n) : Prop :=
  ∀ p : ParentCode n,
    ¬ BEmb Shape.star3.tree (fromCode n hn p) →
    BEmb (fromCode n hn p) (Shape.path 4).tree ∨
    BEmb (fromCode n hn p) (Shape.fork 2 1 1).tree ∨
    BEmb (fromCode n hn p) (Shape.fork 1 2 1).tree ∨
    BEmb (fromCode n hn p) (Shape.fork 0 3 1).tree ∨
    BEmb (fromCode n hn p) (Shape.fork 0 2 2).tree ∨
    BEmb (fromCode n hn p) Shape.q.tree

theorem secondCheck_small (n : Nat) (hn : 0 < n) (h : n ≤ 5) :
    SecondCheck n hn := by
  interval_cases n <;> unfold SecondCheck <;> native_decide +revert

-- A second tree after the three-leaf star must avoid that star.
-- It embeds into one of the six five-vertex patterns below.
theorem second_expansion (T : RootedTree) (h : T.n ≤ 5)
    (hs : ¬ Embeds Shape.star3.tree T) :
    Embeds T (Shape.path 4).tree ∨
    Embeds T (Shape.fork 2 1 1).tree ∨
    Embeds T (Shape.fork 1 2 1).tree ∨
    Embeds T (Shape.fork 0 3 1).tree ∨
    Embeds T (Shape.fork 0 2 2).tree ∨
    Embeds T Shape.q.tree := by
  have hc := secondCheck_small T.n T.nonempty h (codeOf T)
  rw [fromCode_codeOf] at hc
  have hh := hc (fun he => hs ((bemb_iff _ _).mp he))
  simpa only [bemb_iff] using hh

end Openings

-- Replace any one term by a supertree. Every incoming comparison
-- must be ruled out explicitly.
def replaceAt {len : Nat} (seq : Fin len → RootedTree)
    (k : Fin len) (T : RootedTree) : Fin len → RootedTree :=
  fun i => if i = k then T else seq i

theorem bad_replace_at {len : Nat} {seq : Fin len → RootedTree}
    (hb : BadSequence seq) (k : Fin len) (T : RootedTree)
    (hs : T.n ≤ k.val+4) (ho : Embeds (seq k) T)
    (hi : ∀ i : Fin len, i < k → ¬ Embeds (seq i) T) :
    BadSequence (replaceAt seq k T) := by
  constructor
  · intro i
    by_cases he : i = k
    · subst i
      simpa [replaceAt] using hs
    · simpa only [replaceAt,if_neg he] using hb.1 i
  · intro i j hij he
    by_cases hj : j = k
    · subst j
      have hn : i ≠ k := ne_of_lt hij
      apply hi i hij
      simpa [replaceAt, hn] using he
    · by_cases hi' : i = k
      · subst i
        have hh : Embeds T (seq j) := by
          simpa [replaceAt, hj] using he
        exact hb.2 k j hij (embeds_trans ho hh)
      · exact hb.2 i j hij (by
          simpa only [replaceAt,if_neg hi',if_neg hj] using he)

theorem replaceAt_self {len : Nat} (seq : Fin len → RootedTree)
    (k : Fin len) (T : RootedTree) : replaceAt seq k T k = T := by
  simp [replaceAt]

theorem replaceAt_other {len : Nat} (seq : Fin len → RootedTree)
    (k i : Fin len) (T : RootedTree) (h : i ≠ k) :
    replaceAt seq k T i = seq i := by
  simp [replaceAt,h]

-- If the first term has been normalized to S3, any of the six
-- binary five-vertex patterns can replace the second term safely.
theorem star_not_second_pattern (P : Shape)
    (hp : P = .path 4 ∨ P = .fork 2 1 1 ∨ P = .fork 1 2 1 ∨
      P = .fork 0 3 1 ∨ P = .fork 0 2 2 ∨ P = .q) :
    ¬ Embeds Shape.star3.tree P.tree := by
  rcases hp with h|h|h|h|h|h <;> subst P
  · exact Shape.star_not_path _
  · exact Shape.star_not_fork _ _ _
  · exact Shape.star_not_fork _ _ _
  · exact Shape.star_not_fork _ _ _
  · exact Shape.star_not_fork _ _ _
  · exact Shape.star_not_q

theorem normalize_second_after_star {len : Nat} {seq : Fin len → RootedTree}
    (hb : BadSequence seq) (hl : 2 ≤ len)
    (hs : seq ⟨0,by omega⟩ = Shape.star3.tree) :
    ∃ P : Shape, (P = .path 4 ∨ P = .fork 2 1 1 ∨ P = .fork 1 2 1 ∨
      P = .fork 0 3 1 ∨ P = .fork 0 2 2 ∨ P = .q) ∧
      BadSequence (replaceAt seq ⟨1,by omega⟩ P.tree) ∧
      replaceAt seq ⟨1,by omega⟩ P.tree ⟨0,by omega⟩ = Shape.star3.tree ∧
      replaceAt seq ⟨1,by omega⟩ P.tree ⟨1,by omega⟩ = P.tree := by
  have hn : (seq ⟨1,by omega⟩).n ≤ 5 := hb.1 ⟨1,by omega⟩
  have hnstar : ¬ Embeds Shape.star3.tree (seq ⟨1,by omega⟩) := by
    intro he
    apply hb.2 ⟨0,by omega⟩ ⟨1,by omega⟩ (by change 0 < 1; omega)
    simpa only [hs] using he
  have hex : ∃ P : Shape,
      (P = .path 4 ∨ P = .fork 2 1 1 ∨ P = .fork 1 2 1 ∨
       P = .fork 0 3 1 ∨ P = .fork 0 2 2 ∨ P = .q) ∧
      Embeds (seq ⟨1,by omega⟩) P.tree := by
    rcases Openings.second_expansion _ hn hnstar with h|h|h|h|h|h
    · exact ⟨.path 4,Or.inl rfl,h⟩
    · exact ⟨.fork 2 1 1,Or.inr (Or.inl rfl),h⟩
    · exact ⟨.fork 1 2 1,Or.inr (Or.inr (Or.inl rfl)),h⟩
    · exact ⟨.fork 0 3 1,Or.inr (Or.inr (Or.inr (Or.inl rfl))),h⟩
    · exact ⟨.fork 0 2 2,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),h⟩
    · exact ⟨.q,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),h⟩
  obtain ⟨P,hP,he⟩ := hex
  have hsize : P.tree.n ≤ 1+4 := by
    rcases hP with h|h|h|h|h|h <;> subst P <;> decide
  have hin : ∀ i : Fin len, i < (⟨1,by omega⟩ : Fin len) →
      ¬ Embeds (seq i) P.tree := by
    intro i hi
    have h0 : i = (⟨0,by omega⟩ : Fin len) := Fin.ext (by
      change i.val < 1 at hi
      change i.val = 0
      omega)
    rw [h0,hs]
    exact star_not_second_pattern P hP
  refine ⟨P,hP,bad_replace_at hb ⟨1,by omega⟩ P.tree hsize he hin,?_,?_⟩
  · rw [replaceAt_other _ _ _ _ (by intro heq; have := congrArg Fin.val heq; simp at this),hs]
  · exact replaceAt_self _ _ _

end WeakTree3
