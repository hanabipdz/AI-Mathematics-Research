import Tree3Certificates

/-!
The precise remaining obligations for the original weak tree(3) claim.
This file intentionally does not assert them as axioms or fill them with sorry.
-/
namespace WeakTree3

-- Number vertices in a topological order with root 0. Each nonroot
-- vertex has a parent with strictly smaller index. This represents
-- finite rooted trees without requiring a fixed ordering on children.
structure RootedTree where
  n : Nat
  nonempty : 0 < n
  parent : Fin n → Fin n
  root_fixed : ∀ v : Fin n, v.val = 0 → parent v = v
  decreases : ∀ v : Fin n, v.val ≠ 0 → (parent v).val < v.val

def Ancestor (T : RootedTree) (u v : Fin T.n) : Prop :=
  ∃ k : Nat, k ≤ T.n ∧ (T.parent^[k]) v = u

def IsLCA (T : RootedTree) (w u v : Fin T.n) : Prop :=
  Ancestor T w u ∧ Ancestor T w v ∧
    ∀ a : Fin T.n, Ancestor T a u → Ancestor T a v → Ancestor T a w

def Embeds (S T : RootedTree) : Prop :=
  ∃ f : Fin S.n → Fin T.n, Function.Injective f ∧
    ∀ w u v : Fin S.n, IsLCA S w u v → IsLCA T (f w) (f u) (f v)

def BadSequence {len : Nat} (seq : Fin len → RootedTree) : Prop :=
  (∀ i : Fin len, (seq i).n ≤ i.val + 4) ∧
  (∀ i j : Fin len, i < j → ¬ Embeds (seq i) (seq j))

def HasBadSequence (len : Nat) : Prop := ∃ seq : Fin len → RootedTree, BadSequence seq

def ClaimedValue (n : Nat) : Prop :=
  HasBadSequence n ∧ ∀ len : Nat, HasBadSequence len → len ≤ n

-- A coarse branch must meet the stated coarse numerical cap, or the
-- sequence must be dominated by a run in one of the thirteen rows.
def RowCover (len : Nat) : Prop :=
  len + 4 ≤ 3374961778900 ∨
  (∃ s : State, ∃ v : Nat, Run [0, 1, 2, 3, 4] (initial [0, 1, 2, 3, 4] []) 6 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0, 1, 1] (initial [0, 1, 1] []) 7 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0, 1] (initial [0, 1] [5]) 7 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0] (initial [0] [4, 5, 6]) 7 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0] (initial [0] [4, 5, 6]) 8 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0, 1, 1] (initial [0, 1, 1] []) 7 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0, 1] (initial [0, 1] [5]) 8 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0] (initial [0] [4, 5, 6]) 13 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0] (initial [0] [4, 5, 6, 7]) 9 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0] (initial [0] [4, 5, 6]) 14 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0] (initial [0] [4, 5, 6]) 11 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0] (initial [0] [4, 5, 6]) 9 s v ∧ len + 4 ≤ v) ∨
  (∃ s : State, ∃ v : Nat, Run [0] (initial [0] [4, 5]) 10 s v ∧ len + 4 ≤ v)

theorem rowCover_bound {len : Nat} (h : RowCover len) : len ≤ 844424930131960 := by
  unfold RowCover at h
  rcases h with hc | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩ | ⟨s, v, hr, hv⟩
  · omega
  · have hb := row_I_bound hr
    omega
  · have hb := row_II_1_bound hr
    omega
  · have hb := row_II_2_bound hr
    omega
  · have hb := row_II_3_bound hr
    omega
  · have hb := row_II_4_bound hr
    omega
  · have hb := row_III_1_bound hr
    omega
  · have hb := row_III_2_bound hr
    omega
  · have hb := row_III_3_bound hr
    omega
  · have hb := row_III_4a_bound hr
    omega
  · have hb := row_III_4b_bound hr
    omega
  · have hb := row_III_4c_bound hr
    omega
  · have hb := row_III_4d_bound hr
    omega
  · have hb := row_IV_bound hr
    omega

-- MISSING: construct a bad sequence of the target length, proving
-- the fork/path embedding facts and budget conditions for every term.
def LowerConstructionObligation : Prop := HasBadSequence 844424930131960

-- MISSING: justify all prefix enlargements and shape cases, establish
-- every retained comparison as an actual embedding, and simulate
-- the chain/tuple charging argument to obtain a RowCover witness.
def ClassificationObligation : Prop :=
  ∀ len : Nat, HasBadSequence len → RowCover len

-- Conditional interface, NOT an unconditional proof of Giroux's conjecture.
theorem exact_of_completed_obligations
    (lower : LowerConstructionObligation) (upper : ClassificationObligation) :
    ClaimedValue 844424930131960 := by
  refine ⟨lower, ?_⟩
  intro len h
  exact rowCover_bound (upper len h)

end WeakTree3
