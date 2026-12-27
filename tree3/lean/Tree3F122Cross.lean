import Tree3F122Embed
set_option maxHeartbeats 16000000
namespace WeakTree3
open RootedTree
namespace Thin122

theorem shapePathSplit_AH (A lenH lenL : Nat) (hsum : lenH + lenL = A)
    (hH : lenL = 0 ∨ 0 < lenH) :
    (shapePathSplit A lenH lenL hsum hH).A.H.card = lenH := by
  unfold shapePathSplit; dsimp; exact card_finIco (by omega)

theorem shapePathSplit_AL (A lenH lenL : Nat) (hsum : lenH + lenL = A)
    (hH : lenL = 0 ∨ 0 < lenH) :
    (shapePathSplit A lenH lenL hsum hH).A.L.card = lenL := by
  unfold shapePathSplit; dsimp; exact card_finIco (by omega)

theorem shapePathSplit_AR (A lenH lenL : Nat) (hsum : lenH + lenL = A)
    (hH : lenL = 0 ∨ 0 < lenH) :
    (shapePathSplit A lenH lenL hsum hH).A.R.card = 0 := by
  unfold shapePathSplit; simp

theorem shapePathSplit_BH (A lenH lenL : Nat) (hsum : lenH + lenL = A)
    (hH : lenL = 0 ∨ 0 < lenH) :
    (shapePathSplit A lenH lenL hsum hH).B.H.card = 0 := by
  unfold shapePathSplit; simp [RootedTree.Limb.ofChain]

theorem shapePathSplit_BL (A lenH lenL : Nat) (hsum : lenH + lenL = A)
    (hH : lenL = 0 ∨ 0 < lenH) :
    (shapePathSplit A lenH lenL hsum hH).B.L.card = 0 := by
  unfold shapePathSplit; simp [RootedTree.Limb.ofChain]

theorem shapePathSplit_BR (A lenH lenL : Nat) (hsum : lenH + lenL = A)
    (hH : lenL = 0 ∨ 0 < lenH) :
    (shapePathSplit A lenH lenL hsum hH).B.R.card = 0 := by
  unfold shapePathSplit; simp [RootedTree.Limb.ofChain]

theorem shapeFork0Split_AH (A B ah al bh bl : Nat)
    (hA : ah + al = A) (hB : bh + bl = B)
    (hal : 0 < al → 0 < ah) (hbl : 0 < bl → 0 < bh) :
    (shapeFork0Split A B ah al bh bl hA hB hal hbl).A.H.card = ah := by
  unfold shapeFork0Split; dsimp; exact card_finIco (by omega)

theorem shapeFork0Split_AL (A B ah al bh bl : Nat)
    (hA : ah + al = A) (hB : bh + bl = B)
    (hal : 0 < al → 0 < ah) (hbl : 0 < bl → 0 < bh) :
    (shapeFork0Split A B ah al bh bl hA hB hal hbl).A.L.card = al := by
  unfold shapeFork0Split; dsimp; exact card_finIco (by omega)

theorem shapeFork0Split_AR (A B ah al bh bl : Nat)
    (hA : ah + al = A) (hB : bh + bl = B)
    (hal : 0 < al → 0 < ah) (hbl : 0 < bl → 0 < bh) :
    (shapeFork0Split A B ah al bh bl hA hB hal hbl).A.R.card = 0 := by
  unfold shapeFork0Split; simp

theorem shapeFork0Split_BH (A B ah al bh bl : Nat)
    (hA : ah + al = A) (hB : bh + bl = B)
    (hal : 0 < al → 0 < ah) (hbl : 0 < bl → 0 < bh) :
    (shapeFork0Split A B ah al bh bl hA hB hal hbl).B.H.card = bh := by
  unfold shapeFork0Split; dsimp; exact card_finIco (by omega)

theorem shapeFork0Split_BL (A B ah al bh bl : Nat)
    (hA : ah + al = A) (hB : bh + bl = B)
    (hal : 0 < al → 0 < ah) (hbl : 0 < bl → 0 < bh) :
    (shapeFork0Split A B ah al bh bl hA hB hal hbl).B.L.card = bl := by
  unfold shapeFork0Split; dsimp; exact card_finIco (by omega)

theorem shapeFork0Split_BR (A B ah al bh bl : Nat)
    (hA : ah + al = A) (hB : bh + bl = B)
    (hal : 0 < al → 0 < ah) (hbl : 0 < bl → 0 < bh) :
    (shapeFork0Split A B ah al bh bl hA hB hal hbl).B.R.card = 0 := by
  unfold shapeFork0Split; simp

theorem pathShape_embeds {T : RootedTree} (A ah al : Nat)
    (hsum : ah + al = A) (hH : al = 0 ∨ 0 < ah)
    (E : RootSplit T)
    (h1 : ah ≤ E.A.H.card) (h2 : al ≤ E.A.L.card)
    (h3 : 0 ≤ E.A.R.card) (h4 : 0 ≤ E.B.H.card)
    (h5 : 0 ≤ E.B.L.card) (h6 : 0 ≤ E.B.R.card) :
    Embeds (Shape.path A).tree T := by
  let P := shapePathSplit A ah al hsum hH
  have c1 : P.A.H.card = ah := shapePathSplit_AH A ah al hsum hH
  have c2 : P.A.L.card = al := shapePathSplit_AL A ah al hsum hH
  have c3 : P.A.R.card = 0 := shapePathSplit_AR A ah al hsum hH
  have c4 : P.B.H.card = 0 := shapePathSplit_BH A ah al hsum hH
  have c5 : P.B.L.card = 0 := shapePathSplit_BL A ah al hsum hH
  have c6 : P.B.R.card = 0 := shapePathSplit_BR A ah al hsum hH
  exact P.embeds_of_counts E (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem fork0Shape_embeds {T : RootedTree} (A B ah al bh bl : Nat)
    (hA : ah + al = A) (hB : bh + bl = B)
    (hal : 0 < al → 0 < ah) (hbl : 0 < bl → 0 < bh)
    (E : RootSplit T)
    (h1 : ah ≤ E.A.H.card) (h2 : al ≤ E.A.L.card)
    (h3 : 0 ≤ E.A.R.card) (h4 : bh ≤ E.B.H.card)
    (h5 : bl ≤ E.B.L.card) (h6 : 0 ≤ E.B.R.card) :
    Embeds (Shape.fork 0 A B).tree T := by
  let P := shapeFork0Split A B ah al bh bl hA hB hal hbl
  have c1 : P.A.H.card = ah := shapeFork0Split_AH A B ah al bh bl hA hB hal hbl
  have c2 : P.A.L.card = al := shapeFork0Split_AL A B ah al bh bl hA hB hal hbl
  have c3 : P.A.R.card = 0 := shapeFork0Split_AR A B ah al bh bl hA hB hal hbl
  have c4 : P.B.H.card = bh := shapeFork0Split_BH A B ah al bh bl hA hB hal hbl
  have c5 : P.B.L.card = bl := shapeFork0Split_BL A B ah al bh bl hA hB hal hbl
  have c6 : P.B.R.card = 0 := shapeFork0Split_BR A B ah al bh bl hA hB hal hbl
  exact P.embeds_of_counts E (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

-- Embed a represented fork-shape tree into a target via explicit root-split counts.
theorem forkRep_embeds_target {S T : RootedTree} {p : ForkCode}
    (hp : S.Represents p) (hp0 : p.h = 0) (E : RootSplit T)
    (hshape : Embeds p.shape.tree T) : Embeds S T :=
  embeds_trans hp.2.2.1 hshape

theorem fork_to_one {S T : RootedTree} {p : ForkCode} {a c : Nat}
    (hp : S.Represents p) (hp0 : p.h = 0)
    (hq : Represents T (.one a c))
    (h : (p.a ≤ a ∧ p.b ≤ c) ∨ (p.a ≤ c ∧ p.b ≤ a)) : Embeds S T := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := hq
  have hgen : p.genuine := hp.1
  have hba : p.b ≤ p.a := hgen.1
  have hshape : Embeds p.shape.tree T := by
    rcases h with hdir | hswap
    · rcases hdir with ⟨haa, hbc⟩
      by_cases hb0 : p.b = 0
      · have hsh : p.shape = Shape.path p.a := by simp [ForkCode.shape, hb0]
        rw [hsh]
        by_cases ha0 : p.a = 0
        · rw [ha0]
          exact pathShape_embeds 0 0 0 rfl (Or.inl rfl) D
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pathShape_embeds p.a 1 (p.a - 1) (by omega) (Or.inr (by omega)) D
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have hsh : p.shape = Shape.fork 0 p.a p.b := by simp [ForkCode.shape, hb0, hp0]
        rw [hsh]
        exact fork0Shape_embeds p.a p.b 1 (p.a - 1) p.b 0 (by omega) rfl
          (by omega) (by omega) D (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
    · rcases hswap with ⟨hac, hba'⟩
      let Eflip : RootSplit T := D.flip
      have f1 : Eflip.A.H.card = c := by simp [Eflip, RootedTree.RootSplit.flip, h4]
      have f2 : Eflip.A.L.card = 0 := by simp [Eflip, RootedTree.RootSplit.flip, h5]
      have f3 : Eflip.A.R.card = 0 := by simp [Eflip, RootedTree.RootSplit.flip, h6]
      have f4 : Eflip.B.H.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, h1]
      have f5 : Eflip.B.L.card = a := by simp [Eflip, RootedTree.RootSplit.flip, h2]
      have f6 : Eflip.B.R.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, h3]
      have hshapeFlip : Embeds p.shape.tree T := by
        by_cases hb0 : p.b = 0
        · have hsh : p.shape = Shape.path p.a := by simp [ForkCode.shape, hb0]
          rw [hsh]
          exact pathShape_embeds p.a p.a 0 (by omega) (Or.inl rfl) Eflip
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have hsh : p.shape = Shape.fork 0 p.a p.b := by simp [ForkCode.shape, hb0, hp0]
          rw [hsh]
          exact fork0Shape_embeds p.a p.b p.a 0 1 (p.b - 1) (by omega) (by omega)
            (by omega) (by omega) Eflip
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact hshapeFlip
  exact embeds_trans hp.2.2.1 hshape

theorem fork_to_two {S T : RootedTree} {p : ForkCode} {a b : Nat}
    (hp : S.Represents p) (hp0 : p.h = 0)
    (hq : Represents T (.two a b))
    (h : (p.a ≤ a ∧ p.b ≤ b) ∨ (p.a ≤ b ∧ p.b ≤ a)) : Embeds S T := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6, hba⟩ := hq
  have hgen : p.genuine := hp.1
  have hpba : p.b ≤ p.a := hgen.1
  have hshape : Embeds p.shape.tree T := by
    by_cases hb0 : p.b = 0
    · have hsh : p.shape = Shape.path p.a := by simp [ForkCode.shape, hb0]
      have hpa : p.a ≤ a := by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · omega
      rw [hsh]
      by_cases ha0 : p.a = 0
      · rw [ha0]
        exact pathShape_embeds 0 0 0 rfl (Or.inl rfl) D
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pathShape_embeds p.a 1 (p.a - 1) (by omega) (Or.inr (by omega)) D
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hsh : p.shape = Shape.fork 0 p.a p.b := by simp [ForkCode.shape, hb0, hp0]
      have hpa : p.a ≤ a := by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · omega
      have hpb : p.b ≤ b := by
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · omega
      rw [hsh]
      exact fork0Shape_embeds p.a p.b 1 (p.a - 1) 1 (p.b - 1) (by omega) (by omega)
        (by omega) (by omega) D (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
  exact embeds_trans hp.2.2.1 hshape

theorem one_to_two {S T : RootedTree} {a c : Nat} {b d : Nat}
    (hp : Represents S (.one a c)) (hq : Represents T (.two b d))
    (h : (a ≤ b ∧ c ≤ d) ∨ (a ≤ d ∧ c ≤ b)) : Embeds S T := by
  obtain ⟨D, d1, d2, d3, d4, d5, d6⟩ := hp
  obtain ⟨E, e1, e2, e3, e4, e5, e6, edb⟩ := hq
  have hBL : D.B.L = ∅ := Finset.card_eq_zero.mp d5
  have hBR : D.B.R = ∅ := Finset.card_eq_zero.mp d6
  have hsplit : ∀ (F : RootSplit T),
      F.A.H.card = 1 → F.A.L.card = b → F.A.R.card = 1 →
      F.B.H.card = 1 → F.B.L.card = d → F.B.R.card = 1 →
      a ≤ b → c ≤ d → Embeds S T := by
    intro F f1 f2 f3 f4 f5 f6 hab hcd
    by_cases hc : c = 0
    · subst c
      exact D.embeds_of_counts F (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · have hpos : 0 < D.B.H.card := by omega
      obtain ⟨E', hEA, hEH, hEL, hER⟩ :=
        WeakTree3.Thin122.RootedTree.RootSplit.splitBChain D hBL hBR hpos
      have c1 : E'.A.H.card = 1 := by rw [hEA]; exact d1
      have c2 : E'.A.L.card = a := by rw [hEA]; exact d2
      have c3 : E'.A.R.card = 1 := by rw [hEA]; exact d3
      exact E'.embeds_of_counts F (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
  have hflip : ∀ (F : RootSplit T),
      F.A.H.card = 1 → F.A.L.card = d → F.A.R.card = 1 →
      F.B.H.card = 1 → F.B.L.card = b → F.B.R.card = 1 →
      a ≤ d → c ≤ b → Embeds S T := by
    intro F f1 f2 f3 f4 f5 f6 had hcb
    by_cases hc : c = 0
    · subst c
      exact D.embeds_of_counts F (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · have hpos : 0 < D.B.H.card := by omega
      obtain ⟨E', hEA, hEH, hEL, hER⟩ :=
        WeakTree3.Thin122.RootedTree.RootSplit.splitBChain D hBL hBR hpos
      have c1 : E'.A.H.card = 1 := by rw [hEA]; exact d1
      have c2 : E'.A.L.card = a := by rw [hEA]; exact d2
      have c3 : E'.A.R.card = 1 := by rw [hEA]; exact d3
      exact E'.embeds_of_counts F (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
  rcases h with ⟨hab, hcd⟩ | ⟨had, hcb⟩
  · exact hsplit E e1 e2 e3 e4 e5 e6 hab hcd
  · let Eflip : RootSplit T := E.flip
    have f1 : Eflip.A.H.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, e4]
    have f2 : Eflip.A.L.card = d := by simp [Eflip, RootedTree.RootSplit.flip, e5]
    have f3 : Eflip.A.R.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, e6]
    have f4 : Eflip.B.H.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, e1]
    have f5 : Eflip.B.L.card = b := by simp [Eflip, RootedTree.RootSplit.flip, e2]
    have f6 : Eflip.B.R.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, e3]
    exact hflip Eflip f1 f2 f3 f4 f5 f6 had hcb

theorem toTerm_le_embeds {S T : RootedTree} {p q : Code}
    (hp : Represents S p) (hq : Represents T q)
    (hnp : Normalized p) (hnq : Normalized q)
    (hle : (toTerm p).le (toTerm q)) : Embeds S T := by
  cases p with
  | fork fp =>
    cases q with
    | fork fq =>
      have hpF : S.Represents fp := hp.1
      have hqF : T.Represents fq := hq.1
      have hp0 : fp.h = 0 := hp.2
      have hq0 : fq.h = 0 := hq.2
      have hba_p : fp.b ≤ fp.a := hpF.1.1
      have hba_q : fq.b ≤ fq.a := hqF.1.1
      have hcond : fp.a ≤ fq.a ∧ fp.b ≤ fq.b := by
        simp only [toTerm, Terminal.Code.le, Terminal.Code.direct, Terminal.Code.flip] at hle
        rcases hle with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
        · exact ⟨h1, h3⟩
        · exact ⟨by omega, by omega⟩
      have hcle : Code.le (.fork fp) (.fork fq) := by
        change fp.le fq
        exact ⟨by omega, hcond.1, hcond.2⟩
      exact Thin122.embeds hp hq hcle
    | one a c =>
      have hcond : (fp.a ≤ a ∧ fp.b ≤ c) ∨ (fp.a ≤ c ∧ fp.b ≤ a) := by
        simp only [toTerm, Terminal.Code.le, Terminal.Code.direct, Terminal.Code.flip] at hle
        rcases hle with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h1, h3⟩
      exact fork_to_one hp.1 hp.2 hq hcond
    | two a b =>
      have hcond : (fp.a ≤ a ∧ fp.b ≤ b) ∨ (fp.a ≤ b ∧ fp.b ≤ a) := by
        simp only [toTerm, Terminal.Code.le, Terminal.Code.direct, Terminal.Code.flip] at hle
        rcases hle with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h1, h3⟩
      exact fork_to_two hp.1 hp.2 hq hcond
  | one a c =>
    cases q with
    | fork fq =>
      simp [toTerm, Terminal.Code.le, Terminal.Code.direct, Terminal.Code.flip] at hle
    | one A C =>
      have hcond : a ≤ A ∧ c ≤ C := by
        simp only [toTerm, Terminal.Code.le, Terminal.Code.direct, Terminal.Code.flip] at hle
        rcases hle with ⟨h1, _, h3, _⟩ | hbad
        · exact ⟨h1, h3⟩
        · simp at hbad
      have hcle : Code.le (.one a c) (.one A C) := hcond
      exact Thin122.embeds hp hq hcle
    | two A B =>
      have hcond : (a ≤ A ∧ c ≤ B) ∨ (a ≤ B ∧ c ≤ A) := by
        simp only [toTerm, Terminal.Code.le, Terminal.Code.direct, Terminal.Code.flip] at hle
        rcases hle with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h1, h3⟩
      exact one_to_two hp hq hcond
  | two a b =>
    cases q with
    | fork fq =>
      simp [toTerm, Terminal.Code.le, Terminal.Code.direct, Terminal.Code.flip] at hle
    | one A C =>
      simp [toTerm, Terminal.Code.le, Terminal.Code.direct, Terminal.Code.flip] at hle
    | two A B =>
      have hcond : (a ≤ A ∧ b ≤ B) ∨ (a ≤ B ∧ b ≤ A) := by
        simp only [toTerm, Terminal.Code.le, Terminal.Code.direct, Terminal.Code.flip] at hle
        rcases hle with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h1, h3⟩
      obtain ⟨D, d1, d2, d3, d4, d5, d6, db⟩ := hp
      obtain ⟨E, e1, e2, e3, e4, e5, e6, eb⟩ := hq
      rcases hcond with ⟨hab, hbb⟩ | ⟨hab, hbb⟩
      · exact D.embeds_of_counts E (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      · let Eflip : RootSplit T := E.flip
        have f1 : Eflip.A.H.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, e4]
        have f2 : Eflip.A.L.card = B := by simp [Eflip, RootedTree.RootSplit.flip, e5]
        have f3 : Eflip.A.R.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, e6]
        have f4 : Eflip.B.H.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, e1]
        have f5 : Eflip.B.L.card = A := by simp [Eflip, RootedTree.RootSplit.flip, e2]
        have f6 : Eflip.B.R.card = 1 := by simp [Eflip, RootedTree.RootSplit.flip, e3]
        exact D.embeds_of_counts Eflip (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)

end Thin122
end WeakTree3
