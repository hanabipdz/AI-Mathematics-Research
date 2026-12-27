import Tree3TerminalArithmetic

/-! Normalization of Thin122 codes and their terminal-code mapping. -/
set_option maxHeartbeats 8000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3
namespace RootedTree
namespace RootSplit

-- Replace the B limb of a root split by an arbitrary pure chain with the same vertices.
theorem replaceBChain {T : RootedTree} (D : RootSplit T)
    (C : Finset (Fin T.n))
    (hCchain : ∀ u ∈ C, ∀ v ∈ C, Ancestor T u v ↔ u.val ≤ v.val)
    (hC : C = D.B.H ∪ D.B.R) (hBL : D.B.L = ∅) :
    ∃ E : RootSplit T, E.A = D.A ∧ E.B.H = C ∧ E.B.L = ∅ ∧ E.B.R = ∅ := by
  let B' : RootedTree.Limb T := RootedTree.Limb.ofChain C hCchain
  have hBall : B'.all = D.B.all := by
    ext u
    simp [RootedTree.Limb.all, B', RootedTree.Limb.ofChain, hC, hBL]
  refine ⟨{
    A := D.A
    B := B'
    cover := by
      intro u
      rcases D.cover u with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [hBall]; exact h))
    nonrootA := D.nonrootA
    nonrootB := by
      intro u hu
      rw [hBall] at hu
      exact D.nonrootB u hu
    cross := by
      intro u hu v hv
      rw [hBall] at hv
      exact D.cross u hu v hv }, rfl, rfl, rfl, rfl⟩


end RootSplit
end RootedTree

namespace Thin122

open RootedTree

theorem limb_all_chain_of_L_empty {T : RootedTree} (P : RootedTree.Limb T)
    (hL : P.L = ∅) :
    ∀ u ∈ P.all, ∀ v ∈ P.all, Ancestor T u v ∨ Ancestor T v u := by
  intro u hu v hv
  rcases (P.mem_all u).mp hu with ⟨i, hi⟩
  rcases (P.mem_all v).mp hv with ⟨j, hj⟩
  cases i with
  | head =>
    have hiH : u ∈ P.H := hi
    cases j with
    | head =>
      have hjH : v ∈ P.H := hj
      have h := P.chainH u hiH v hjH
      by_cases hle : u.val ≤ v.val
      · left; exact h.mpr hle
      · right; exact (P.chainH v hjH u hiH).mpr (by omega)
    | left =>
      have hjL : v ∈ P.L := hj
      exact False.elim (by rw [hL] at hjL; exact Finset.notMem_empty _ hjL)
    | right =>
      have hjR : v ∈ P.R := hj
      left; exact (P.toR u hiH v hjR).1
  | left =>
    have hiL : u ∈ P.L := hi
    exact False.elim (by rw [hL] at hiL; exact Finset.notMem_empty _ hiL)
  | right =>
    have hiR : u ∈ P.R := hi
    cases j with
    | head =>
      have hjH : v ∈ P.H := hj
      right; exact (P.toR v hjH u hiR).1
    | left =>
      have hjL : v ∈ P.L := hj
      exact False.elim (by rw [hL] at hjL; exact Finset.notMem_empty _ hjL)
    | right =>
      have hjR : v ∈ P.R := hj
      have h := P.chainR u hiR v hjR
      by_cases hle : u.val ≤ v.val
      · left; exact h.mpr hle
      · right; exact (P.chainR v hjR u hiR).mpr (by omega)

theorem no_branch_nonroot_of_rootSplit {T : RootedTree} (D : RootSplit T)
    (hA : ∀ u ∈ D.A.all, ∀ v ∈ D.A.all, Ancestor T u v ∨ Ancestor T v u)
    (hB : ∀ u ∈ D.B.all, ∀ v ∈ D.B.all, Ancestor T u v ∨ Ancestor T v u) :
    ∀ w : Fin T.n, w ≠ T.root → ¬ T.Branch w := by
  intro w hw hbr
  obtain ⟨x, y, hwx, hwy, hl⟩ := hbr
  have hmem : ∀ z : Fin T.n, z ≠ T.root → z ∈ D.A.all ∨ z ∈ D.B.all := by
    intro z hz
    rcases D.cover z with h | h | h
    · exact False.elim (hz h)
    · exact Or.inl h
    · exact Or.inr h
  have hdescA : ∀ {w z : Fin T.n}, w ∈ D.A.all → Ancestor T w z → z ≠ T.root → z ∈ D.A.all := by
    intro w z hwA hwz hz
    rcases hmem z hz with hzA | hzB
    · exact hzA
    · exact False.elim ((D.cross w hwA z hzB).1 hwz)
  have hdescB : ∀ {w z : Fin T.n}, w ∈ D.B.all → Ancestor T w z → z ≠ T.root → z ∈ D.B.all := by
    intro w z hwB hwz hz
    rcases hmem z hz with hzA | hzB
    · exact False.elim ((D.cross z hzA w hwB).2 hwz)
    · exact hzB
  have hx0 : x ≠ T.root := by
    intro h
    rw [h] at hl
    exact hw (T.ancestor_antisymm hl.1 (T.root_ancestor _))
  have hy0 : y ≠ T.root := by
    intro h
    rw [h] at hl
    exact hw (T.ancestor_antisymm hl.2.1 (T.root_ancestor _))
  have hlca_symm : IsLCA T w y x :=
    ⟨hl.2.1, hl.1, fun a ha hb => hl.2.2 a hb ha⟩
  have hcontra : ∀ a b : Fin T.n, Ancestor T w a → Ancestor T w b → IsLCA T w a b →
      w ≠ a → w ≠ b → Ancestor T a b → False := by
    intro a b hwa hwb hlab hneA hneB hab
    have haw := hlab.2.2 a (T.ancestor_refl a) hab
    exact hneA (T.ancestor_antisymm hwa haw)
  rcases hmem w hw with hwA | hwB
  · have hxA := hdescA hwA hl.1 hx0
    have hyA := hdescA hwA hl.2.1 hy0
    rcases hA x hxA y hyA with hxy | hyx
    · exact hcontra x y hl.1 hl.2.1 hl hwx hwy hxy
    · exact hcontra y x hl.2.1 hl.1 hlca_symm hwy hwx hyx
  · have hxB := hdescB hwB hl.1 hx0
    have hyB := hdescB hwB hl.2.1 hy0
    rcases hB x hxB y hyB with hxy | hyx
    · exact hcontra x y hl.1 hl.2.1 hl hwx hwy hxy
    · exact hcontra y x hl.2.1 hl.1 hlca_symm hwy hwx hyx

theorem two_zero_rep {T : RootedTree} {a : Nat}
    (hp : Represents T (.two a 0)) : Represents T (.one a 2) := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6, _⟩ := hp
  have hBL : D.B.L = ∅ := Finset.card_eq_zero.mp h5
  have hBRpos : D.B.R.Nonempty := Finset.card_pos.mp (by omega)
  have hBHpos : D.B.H.Nonempty := D.B.supportR hBRpos
  have hCchain : ∀ u ∈ D.B.H ∪ D.B.R, ∀ v ∈ D.B.H ∪ D.B.R,
      Ancestor T u v ↔ u.val ≤ v.val := by
    intro u hu v hv
    rcases Finset.mem_union.mp hu with huH | huR
    · rcases Finset.mem_union.mp hv with hvH | hvR
      · exact D.B.chainH u huH v hvH
      · have hto := D.B.toR u huH v hvR
        constructor
        · intro _; exact T.ancestor_le hto.1
        · intro _; exact hto.1
    · rcases Finset.mem_union.mp hv with hvH | hvR
      · have hto := D.B.toR v hvH u huR
        constructor
        · intro h
          have hvu : v.val ≤ u.val := T.ancestor_le hto.1
          have huv : u.val ≤ v.val := T.ancestor_le h
          have heq : u = v := Fin.ext (by omega)
          exact False.elim (hto.2 heq.symm)
        · intro hle
          have hvu : v.val ≤ u.val := T.ancestor_le hto.1
          have heq : u = v := Fin.ext (by omega)
          exact False.elim (hto.2 heq.symm)
      · exact D.B.chainR u huR v hvR
  have hE := D.replaceBChain (D.B.H ∪ D.B.R) hCchain rfl hBL
  obtain ⟨E, hEA, hEBH, hEBL, hEBR⟩ := hE
  refine ⟨E, by rw [hEA]; exact h1, by rw [hEA]; exact h2,
    by rw [hEA]; exact h3, ?_, by simp [hEBL], by simp [hEBR]⟩
  rw [hEBH]
  have hdisj : Disjoint D.B.H D.B.R := Finset.disjoint_left.mpr (by
    intro u hu hv
    exact (D.B.toR u hu u hv).2 rfl)
  rw [Finset.card_union_of_disjoint hdisj]
  omega

end Thin122
end WeakTree3

namespace WeakTree3
namespace Thin122

open RootedTree

def Normalized : Code → Prop
  | .fork p => p.h = 0
  | .one a _ => 1 ≤ a
  | .two _ b => 1 ≤ b

theorem one_zero_no_branch {T : RootedTree} {c : Nat}
    (hp : Represents T (.one 0 c)) :
    ∀ w : Fin T.n, w ≠ T.root → ¬ T.Branch w := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := hp
  have hAL : D.A.L = ∅ := Finset.card_eq_zero.mp h2
  have hBL : D.B.L = ∅ := Finset.card_eq_zero.mp h5
  exact no_branch_nonroot_of_rootSplit D
    (limb_all_chain_of_L_empty D.A hAL)
    (limb_all_chain_of_L_empty D.B hBL)

theorem exists_normalized_rep {T : RootedTree}
    (hs : ¬ Embeds Shape.star3.tree T) (p : Code) (hp : Represents T p) :
    ∃ q, Represents T q ∧ Normalized q := by
  cases p with
  | fork p =>
    exact ⟨.fork p, hp, hp.2⟩
  | one a c =>
    by_cases ha : a = 0
    · subst a
      have hno_raw := T.fork_of_no_nonroot_branch hs
        (by
          rintro ⟨w, hw0, hb⟩
          exact one_zero_no_branch hp w hw0 hb)
      obtain ⟨q, hq, hqh⟩ := hno_raw
      exact ⟨.fork q, ⟨hq, hqh⟩, hqh⟩
    · refine ⟨.one a c, hp, ?_⟩
      change 1 ≤ a
      omega
  | two a b =>
    by_cases hb : b = 0
    · subst b
      have h1 : Represents T (.one a 2) := two_zero_rep hp
      by_cases ha : a = 0
      · subst a
        have hno_raw := T.fork_of_no_nonroot_branch hs
          (by
            rintro ⟨w, hw0, hbr⟩
            exact one_zero_no_branch h1 w hw0 hbr)
        obtain ⟨q, hq, hqh⟩ := hno_raw
        exact ⟨.fork q, ⟨hq, hqh⟩, hqh⟩
      · refine ⟨.one a 2, h1, ?_⟩
        change 1 ≤ a
        omega
    · refine ⟨.two a b, hp, ?_⟩
      change 1 ≤ b
      omega

end Thin122

namespace Thin122

def toTerm : Code → Terminal.Code
  | .fork p => ⟨p.a, 0, p.b, 0⟩
  | .one a c => ⟨a, 1, c, 0⟩
  | .two a b => ⟨a, 1, b, 1⟩

theorem toTerm_valid_norm {T : RootedTree} {q : Code}
    (hp : Represents T q) (hn : Normalized q) : (toTerm q).valid := by
  cases q with
  | fork p =>
    simp [toTerm, Terminal.Code.valid]
  | one a c =>
    simp only [toTerm, Terminal.Code.valid]
    have ha : 1 ≤ a := hn
    omega
  | two a b =>
    simp only [toTerm, Terminal.Code.valid]
    have hb : 1 ≤ b := hn
    have hba : b ≤ a := by
      obtain ⟨D, h1, h2, h3, h4, h5, h6, h7⟩ := hp
      exact h7
    omega

theorem toTerm_normal {T : RootedTree} {q : Code}
    (hp : Represents T q) (hn : Normalized q) : (toTerm q).normal := by
  cases q with
  | fork p =>
    have hba : p.b ≤ p.a := hp.1.1.1
    simp [toTerm, Terminal.Code.normal, hba]
  | one a c =>
    simp [toTerm, Terminal.Code.normal]
  | two a b =>
    have hb : 1 ≤ b := hn
    have hba : b ≤ a := by
      obtain ⟨D, h1, h2, h3, h4, h5, h6, h7⟩ := hp
      exact h7
    simp [toTerm, Terminal.Code.normal, hba]

theorem toTerm_cost_norm (q : Code) (hn : Normalized q) :
    (toTerm q).cost = q.cost := by
  cases q with
  | fork p =>
    simp only [toTerm, Code.cost, Terminal.Code.cost, ForkCode.cost]
    have hh : p.h = 0 := hn
    omega
  | one a c => simp [toTerm, Code.cost, Terminal.Code.cost] <;> omega
  | two a b => simp [toTerm, Code.cost, Terminal.Code.cost] <;> omega

theorem toTerm_cost_eq {T : RootedTree} {q : Code}
    (hp : Represents T q) (hn : Normalized q) : (toTerm q).cost = T.n := by
  rw [toTerm_cost_norm q hn]
  exact cost_eq hp

end Thin122
end WeakTree3
