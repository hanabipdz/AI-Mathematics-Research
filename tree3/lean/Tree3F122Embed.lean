import Tree3F122Norm

/-! Embedding helpers for the F(1,2,2) terminal-code comparison. -/
set_option maxHeartbeats 12000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3
namespace Thin122

open RootedTree

namespace RootedTree
namespace RootSplit

theorem splitBChain {T : RootedTree} (D : RootSplit T)
    (hBL : D.B.L = ∅) (hBR : D.B.R = ∅)
    (hpos : 0 < D.B.H.card) :
    ∃ E : RootSplit T, E.A = D.A ∧ E.B.H.card = 1 ∧
      E.B.L.card = D.B.H.card - 1 ∧ E.B.R.card = 0 := by
  classical
  let iso := D.B.H.orderIsoOfFin rfl
  let u0 : Fin T.n := iso ⟨0, hpos⟩
  have hu0 : u0 ∈ D.B.H := (iso ⟨0, hpos⟩).property
  have hmin : ∀ v ∈ D.B.H, u0.val ≤ v.val := by
    intro v hv
    let k : Fin D.B.H.card := (D.B.H.orderIsoOfFin rfl).symm ⟨v, hv⟩
    have hk : (⟨0, hpos⟩ : Fin D.B.H.card) ≤ k := Nat.zero_le _
    have hle := Fin.val_le_of_le (iso.monotone hk)
    simpa [iso, u0, k] using hle
  let H' : Finset (Fin T.n) := {u0}
  let L' : Finset (Fin T.n) := D.B.H.erase u0
  let B' : RootedTree.Limb T := {
    H := H'
    L := L'
    R := ∅
    chainH := by
      intro u hu v hv
      simp only [H', Finset.mem_singleton] at hu hv
      subst hu; subst hv
      simp only [T.ancestor_refl, le_rfl]
    chainL := by
      intro u hu v hv
      have huH : u ∈ D.B.H := Finset.mem_of_mem_erase hu
      have hvH : v ∈ D.B.H := Finset.mem_of_mem_erase hv
      exact D.B.chainH u huH v hvH
    chainR := by
      intro u hu
      simp at hu
    toL := by
      intro u hu v hv
      simp only [H', Finset.mem_singleton] at hu
      subst hu
      have hvH : v ∈ D.B.H := Finset.mem_of_mem_erase hv
      have hvne : v ≠ u0 := (Finset.mem_erase.mp hv).1
      have hanc : Ancestor T u0 v := (D.B.chainH u0 hu0 v hvH).mpr (hmin v hvH)
      refine ⟨hanc, ?_⟩
      intro he; exact hvne he.symm
    toR := by
      intro u hu v hv
      simp at hv
    cross := by
      intro u hu v hv
      simp at hv
    supportL := by
      intro _
      exact ⟨u0, by simp [H']⟩
    supportR := by
      intro h
      rcases h with ⟨v, hv⟩
      simp at hv
  }
  have hBall : B'.all = D.B.all := by
    ext u
    simp [RootedTree.Limb.all, B', H', L', hBL, hBR, hu0]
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
      exact D.cross u hu v hv }, rfl, ?_, ?_, ?_⟩
  · simp [B', H']
  · simp only [B', L']
    rw [Finset.card_erase_of_mem hu0]
  · simp [B']

end RootSplit
end RootedTree

noncomputable def finIco (lo len n : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => lo ≤ i.val ∧ i.val < lo + len)

theorem mem_finIco {lo len n : Nat} {u : Fin n} :
    u ∈ finIco lo len n ↔ lo ≤ u.val ∧ u.val < lo + len := by
  simp [finIco]

theorem card_finIco {lo len n : Nat} (h : lo + len ≤ n) :
    (finIco lo len n).card = len := by
  let e : Fin len ↪ Fin n :=
    ⟨fun i => ⟨lo + i.val, by have := i.isLt; omega⟩,
     fun a b hab => Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)⟩
  have himg : Finset.univ.map e = finIco lo len n := by
    ext u
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩
      have hi := i.isLt
      exact (mem_finIco).mpr ⟨by dsimp [e]; exact Nat.le_add_right _ _, by dsimp [e]; exact Nat.add_lt_add_left hi lo⟩
    · intro hu
      have hu' := (mem_finIco).mp hu
      refine ⟨⟨u.val - lo, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp [e]
      exact Nat.add_sub_of_le hu'.1
  rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem finIco_nonempty {lo len n : Nat} (h : lo + len ≤ n) (hpos : 0 < len) :
    (finIco lo len n).Nonempty := by
  refine ⟨⟨lo, by omega⟩, ?_⟩
  exact (mem_finIco).mpr ⟨le_rfl, Nat.lt_add_of_pos_right hpos⟩

noncomputable def shapePathSplit (A lenH lenL : Nat) (hsum : lenH + lenL = A)
    (hH : lenL = 0 ∨ 0 < lenH) :
    RootedTree.RootSplit (Shape.path A).tree := by
  classical
  let n := A + 1
  let HA : Finset (Fin n) := finIco 1 lenH n
  let LA : Finset (Fin n) := finIco (1 + lenH) lenL n
  let B : RootedTree.Limb (Shape.path A).tree := RootedTree.Limb.ofChain ∅ (by simp)
  have hBA : B.all = ∅ := by
    simp [B, RootedTree.Limb.all, RootedTree.Limb.ofChain]
  let A' : RootedTree.Limb (Shape.path A).tree := {
    H := HA
    L := LA
    R := ∅
    chainH := by
      intro u hu v hv
      have hu' := (mem_finIco.mp hu)
      have hv' := (mem_finIco.mp hv)
      rw [Shape.ancestor_iff]
      simp only [Shape.rel]
    chainL := by
      intro u hu v hv
      have hu' := (mem_finIco.mp hu)
      have hv' := (mem_finIco.mp hv)
      rw [Shape.ancestor_iff]
      simp only [Shape.rel]
    chainR := by intro u hu; simp at hu
    toL := by
      intro u hu v hv
      have hu' := (mem_finIco.mp hu)
      have hv' := (mem_finIco.mp hv)
      constructor
      · rw [Shape.ancestor_iff]; simp only [Shape.rel]; omega
      · intro he; have := congrArg Fin.val he; omega
    toR := by intro u hu v hv; simp at hv
    cross := by intro u hu v hv; simp at hv
    supportL := by
      intro hne
      rcases hne with ⟨v, hv⟩
      have hcard : 0 < lenL := by
        rw [← card_finIco (lo := 1 + lenH) (len := lenL) (n := n) (by omega)]
        exact Finset.card_pos.mpr ⟨v, hv⟩
      have hlenH : 0 < lenH := by
        rcases hH with h0 | hpos
        · omega
        · exact hpos
      exact finIco_nonempty (lo := 1) (len := lenH) (n := n) (by omega) hlenH
    supportR := by intro h; simp at h }
  refine {
    A := A'
    B := B
    cover := by
      intro u
      by_cases h0 : u.val = 0
      · left; exact Fin.ext h0
      · right
        have hu_lt : u.val < n := u.isLt
        simp only [n, Shape.size] at hu_lt
        by_cases hlt : u.val < 1 + lenH
        · left
          refine (A'.mem_all u).mpr ?_
          exact ⟨.head, (mem_finIco).mpr ⟨by omega, by omega⟩⟩
        · left
          refine (A'.mem_all u).mpr ?_
          exact ⟨.left, (mem_finIco).mpr ⟨by omega, by omega⟩⟩
    nonrootA := by
      intro u hu he
      rcases (A'.mem_all u).mp hu with ⟨i, hi⟩
      have hpos : 0 < u.val := by
        cases i with
        | head =>
          have h := (mem_finIco.mp hi).1
          omega
        | left =>
          have h := (mem_finIco.mp hi).1
          omega
        | right => exact False.elim (by simpa [A', RootedTree.Limb.part] using hi)
      rw [he] at hpos
      exact Nat.lt_irrefl 0 hpos
    nonrootB := by
      intro u hu he
      rw [hBA] at hu
      exact Finset.notMem_empty _ hu
    cross := by
      intro u hu v hv
      rw [hBA] at hv
      exact False.elim (Finset.notMem_empty _ hv) }

noncomputable def shapeFork0Split (A B ah al bh bl : Nat)
    (hA : ah + al = A) (hB : bh + bl = B)
    (hal : 0 < al → 0 < ah) (hbl : 0 < bl → 0 < bh) :
    RootedTree.RootSplit (Shape.fork 0 A B).tree := by
  classical
  let n := 1 + A + B
  let HA : Finset (Fin n) := finIco 1 ah n
  let LA : Finset (Fin n) := finIco (1 + ah) al n
  let HB : Finset (Fin n) := finIco (1 + A) bh n
  let LB : Finset (Fin n) := finIco (1 + A + bh) bl n
  have hrelA (u v : Fin n) (hu2 : u.val ≤ A) (hv2 : v.val ≤ A) :
      (Shape.fork 0 A B).rel u.val v.val ↔ u.val ≤ v.val := by
    simp only [Shape.rel]
    constructor
    · intro h; exact h.1
    · intro hle
      refine ⟨hle, Or.inr (Or.inl ?_)⟩
      omega
  have hrelB (u v : Fin n) (hu : A < u.val) :
      (Shape.fork 0 A B).rel u.val v.val ↔ u.val ≤ v.val := by
    simp only [Shape.rel]
    constructor
    · intro h; exact h.1
    · intro hle
      refine ⟨hle, Or.inr (Or.inr ?_)⟩
      omega
  let A' : RootedTree.Limb (Shape.fork 0 A B).tree := {
    H := HA
    L := LA
    R := ∅
    chainH := by
      intro u hu v hv
      have hu' := mem_finIco.mp hu
      have hv' := mem_finIco.mp hv
      rw [Shape.ancestor_iff, hrelA u v (by omega) (by omega)]
    chainL := by
      intro u hu v hv
      have hu' := mem_finIco.mp hu
      have hv' := mem_finIco.mp hv
      rw [Shape.ancestor_iff, hrelA u v (by omega) (by omega)]
    chainR := by intro u hu; simp at hu
    toL := by
      intro u hu v hv
      have hu' := mem_finIco.mp hu
      have hv' := mem_finIco.mp hv
      constructor
      · rw [Shape.ancestor_iff]
        exact (hrelA u v (by omega) (by omega)).mpr (by omega)
      · intro he; have := congrArg Fin.val he; omega
    toR := by intro u hu v hv; simp at hv
    cross := by intro u hu v hv; simp at hv
    supportL := by
      intro hne
      rcases hne with ⟨v, hv⟩
      have hcard : 0 < al := by
        rw [← card_finIco (lo := 1 + ah) (len := al) (n := n) (by omega)]
        exact Finset.card_pos.mpr ⟨v, hv⟩
      exact finIco_nonempty (lo := 1) (len := ah) (n := n) (by omega) (hal hcard)
    supportR := by intro h; simp at h }
  let B' : RootedTree.Limb (Shape.fork 0 A B).tree := {
    H := HB
    L := LB
    R := ∅
    chainH := by
      intro u hu v hv
      have hu' := mem_finIco.mp hu
      have hv' := mem_finIco.mp hv
      rw [Shape.ancestor_iff, hrelB u v (by omega)]
    chainL := by
      intro u hu v hv
      have hu' := mem_finIco.mp hu
      have hv' := mem_finIco.mp hv
      rw [Shape.ancestor_iff, hrelB u v (by omega)]
    chainR := by intro u hu; simp at hu
    toL := by
      intro u hu v hv
      have hu' := mem_finIco.mp hu
      have hv' := mem_finIco.mp hv
      constructor
      · rw [Shape.ancestor_iff]
        exact (hrelB u v (by omega)).mpr (by omega)
      · intro he; have := congrArg Fin.val he; omega
    toR := by intro u hu v hv; simp at hv
    cross := by intro u hu v hv; simp at hv
    supportL := by
      intro hne
      rcases hne with ⟨v, hv⟩
      have hcard : 0 < bl := by
        rw [← card_finIco (lo := 1 + A + bh) (len := bl) (n := n) (by omega)]
        exact Finset.card_pos.mpr ⟨v, hv⟩
      exact finIco_nonempty (lo := 1 + A) (len := bh) (n := n) (by omega) (hbl hcard)
    supportR := by intro h; simp at h }
  refine {
    A := A'
    B := B'
    cover := by
      intro u
      by_cases h0 : u.val = 0
      · left; exact Fin.ext h0
      · right
        have hu_lt : u.val < n := u.isLt
        simp only [n, Shape.size] at hu_lt
        by_cases hA' : u.val ≤ A
        · left
          by_cases hlt : u.val < 1 + ah
          · refine (A'.mem_all u).mpr ?_
            exact ⟨.head, (mem_finIco).mpr ⟨by omega, by omega⟩⟩
          · refine (A'.mem_all u).mpr ?_
            exact ⟨.left, (mem_finIco).mpr ⟨by omega, by omega⟩⟩
        · right
          by_cases hlt : u.val < 1 + A + bh
          · refine (B'.mem_all u).mpr ?_
            exact ⟨.head, (mem_finIco).mpr ⟨by omega, by omega⟩⟩
          · refine (B'.mem_all u).mpr ?_
            exact ⟨.left, (mem_finIco).mpr ⟨by omega, by omega⟩⟩
    nonrootA := by
      intro u hu he
      rcases (A'.mem_all u).mp hu with ⟨i, hi⟩
      have hpos : 0 < u.val := by
        cases i with
        | head =>
          have h := (mem_finIco.mp hi).1
          omega
        | left =>
          have h := (mem_finIco.mp hi).1
          omega
        | right => exact False.elim (by simpa [A', RootedTree.Limb.part] using hi)
      rw [he] at hpos
      exact Nat.lt_irrefl 0 hpos
    nonrootB := by
      intro u hu he
      rcases (B'.mem_all u).mp hu with ⟨i, hi⟩
      have hpos : 0 < u.val := by
        cases i with
        | head =>
          have h := (mem_finIco.mp hi).1
          omega
        | left =>
          have h := (mem_finIco.mp hi).1
          omega
        | right => exact False.elim (by simpa [B', RootedTree.Limb.part] using hi)
      rw [he] at hpos
      exact Nat.lt_irrefl 0 hpos
    cross := by
      intro u hu v hv
      rcases (A'.mem_all u).mp hu with ⟨i, hi⟩
      rcases (B'.mem_all v).mp hv with ⟨j, hj⟩
      have huA : 1 ≤ u.val ∧ u.val ≤ A := by
        cases i with
        | head =>
          have h := mem_finIco.mp hi
          omega
        | left =>
          have h := mem_finIco.mp hi
          omega
        | right => exact False.elim (by simpa [A', RootedTree.Limb.part] using hi)
      have hvA : A < v.val := by
        cases j with
        | head =>
          have h := mem_finIco.mp hj
          omega
        | left =>
          have h := mem_finIco.mp hj
          omega
        | right => exact False.elim (by simpa [A', B', RootedTree.Limb.part] using hj)
      constructor
      · intro hanc
        have hr := (Shape.ancestor_iff (Shape.fork 0 A B) u v).mp hanc
        simp only [Shape.rel] at hr
        rcases hr with ⟨hle, h0 | hleA | hgt⟩
        · omega
        · omega
        · omega
      · intro hanc
        have hr := (Shape.ancestor_iff (Shape.fork 0 A B) v u).mp hanc
        simp only [Shape.rel] at hr
        omega }

end Thin122
end WeakTree3
