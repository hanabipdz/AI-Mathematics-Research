import GrahamR.Selection
import GrahamR.Tower
import Mathlib.Data.Fin.VecNotation
import Aesop
import Mathlib.Tactic.FinCases

namespace GrahamR
open scoped BigOperators
set_option maxHeartbeats 4000000

abbrev PairIndex (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

theorem pairIndex_card (N : ℕ) : Fintype.card (PairIndex N) = N.choose 2 := by
  classical
  rw [Fintype.card_subtype]
  calc
    _ = ((Finset.univ : Finset (Fin N)).powersetCard 2).card := by
      apply Finset.card_bij (fun ij _ => {ij.1, ij.2})
      · intro ij hij
        have h := (Finset.mem_filter.mp hij).2
        simp [Finset.mem_powersetCard, ne_of_lt h]
      · intro a ha b hb he
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have h1 : a.1 = b.1 ∨ a.1 = b.2 := by
          have : a.1 ∈ ({b.1,b.2} : Finset (Fin N)) := by rw [← he]; simp
          simpa using this
        have h2 : a.2 = b.1 ∨ a.2 = b.2 := by
          have : a.2 ∈ ({b.1,b.2} : Finset (Fin N)) := by rw [← he]; simp
          simpa using this
        rcases h1 with h1|h1 <;> rcases h2 with h2|h2
        · exact Prod.ext h1 (by omega)
        · exact Prod.ext h1 h2
        · exfalso; omega
        · exact Prod.ext (by omega) h2
      · intro s hs
        obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        rcases lt_or_gt_of_ne hxy with h|h
        · exact ⟨(x,y), by simp [h], rfl⟩
        · exact ⟨(y,x), by simp [h], Finset.pair_comm _ _⟩
    _ = _ := by simp

def Aligned {α : Type*} (a b c d : α) : Prop :=
  (a = b ∧ c = d) ∨ (a = c ∧ b = d)

abbrev PairCode := Option {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

def pairCode (a b : Fin 4) : PairCode :=
  if h : a = b then none else some ⟨(a,b), h⟩

def pairEnds : PairCode → Fin 4 × Fin 4
  | none => (0,0)
  | some p => p.val

theorem pairCode_aligned (a b : Fin 4) :
    Aligned a b (pairEnds (pairCode a b)).1 (pairEnds (pairCode a b)).2 := by
  by_cases h : a = b
  · subst b
    exact Or.inl ⟨rfl, by simp [pairCode, pairEnds]⟩
  · exact Or.inr ⟨by simp [pairCode, pairEnds, h], by simp [pairCode, pairEnds, h]⟩

theorem pairCode_card : Fintype.card PairCode = 13 := by decide

abbrev CodeIndex (N j : ℕ) :=
  (PairIndex N × (Fin j → PairCode)) ⊕ (Fin N × (Fin j → PairCode))

theorem codeIndex_card (N j : ℕ) :
    Fintype.card (CodeIndex N j) = tableBits j N := by
  classical
  have hd : Fintype.card (Fin j → PairCode) = 13^j := by
    rw [Fintype.card_fun, Fintype.card_fin, pairCode_card]
  change Fintype.card ((PairIndex N × (Fin j → PairCode)) ⊕
    (Fin N × (Fin j → PairCode))) = _
  simp only [Fintype.card_sum, Fintype.card_prod, hd, pairIndex_card, Fintype.card_fin]
  unfold tableBits
  ring

abbrev Coloring (N j L : ℕ) :=
  Fin N → (Fin j → Fin 4) → Vertex L → Fin N → (Fin j → Fin 4) → Vertex L → Bool

def ColorSym {N j L : ℕ} (χ : Coloring N j L) : Prop :=
  ∀ x a z y b w, χ x a z y b w = χ y b w x a z

def StableAt {N j L : ℕ} (χ : Coloring N j L) : Prop :=
  ∀ x y z a b a' b', (∀ i, Aligned (a i) (b i) (a' i) (b' i)) →
    χ x a z y b z = χ x a' z y b' z

def codeLeft {j : ℕ} (d : Fin j → PairCode) : Fin j → Fin 4 :=
  fun i => (pairEnds (d i)).1

def codeRight {j : ℕ} (d : Fin j → PairCode) : Fin j → Fin 4 :=
  fun i => (pairEnds (d i)).2

def tableAt {N j L : ℕ} (χ : Coloring N j L) (z : Vertex L) :
    CodeIndex N j → Bool
  | .inl (xy,d) => χ xy.val.1 (codeLeft d) z xy.val.2 (codeRight d) z
  | .inr (x,d) => χ x (codeLeft d) z x (codeRight d) z

/-- Agreement on the finite table implies agreement for every aligned pair. -/
theorem tableAt_sound {N j L : ℕ} {χ : Coloring N j L}
    (hs : ColorSym χ) (ha : StableAt χ) {z w : Vertex L}
    (he : tableAt χ z = tableAt χ w) :
    ∀ x y a b, χ x a z y b z = χ x a w y b w := by
  classical
  have direct (x y : Fin N) (hxy : x ≤ y) (a b : Fin j → Fin 4) :
      χ x a z y b z = χ x a w y b w := by
    let d : Fin j → PairCode := fun i => pairCode (a i) (b i)
    have hal : ∀ i, Aligned (a i) (b i) (codeLeft d i) (codeRight d i) :=
      fun i => pairCode_aligned _ _
    have hh : χ x (codeLeft d) z y (codeRight d) z =
        χ x (codeLeft d) w y (codeRight d) w := by
      rcases lt_or_eq_of_le hxy with hlt|heq
      · exact congrFun he (.inl (⟨(x,y), hlt⟩, d))
      · subst y
        exact congrFun he (.inr (x,d))
    exact (ha x y z a b _ _ hal).trans (hh.trans (ha x y w a b _ _ hal).symm)
  intro x y a b
  rcases le_total x y with h|h
  · exact direct x y h a b
  · exact (hs x a z y b z).trans
      ((direct y x h b a).trans (hs y b w x a w))

def padWord {m n : ℕ} (_h : m ≤ n) (u : Vertex m) : Vertex n :=
  fun i => if hi : i.val < m then u ⟨i.val,hi⟩ else false

theorem padWord_inj {m n : ℕ} (h : m ≤ n) : Function.Injective (padWord h) := by
  intro u v he
  funext i
  have hh := congrFun he (Fin.castLE h i)
  simpa [padWord, i.isLt] using hh

theorem padWord_rect {m n : ℕ} (h : m ≤ n) {a b c d : Vertex m}
    (hr : Rect a b c d) : Rect (padWord h a) (padWord h b)
      (padWord h c) (padWord h d) := by
  refine ⟨(padWord_inj h).ne hr.1, (padWord_inj h).ne hr.2.1,
    (padWord_inj h).ne hr.2.2.1, (padWord_inj h).ne hr.2.2.2.1,
    (padWord_inj h).ne hr.2.2.2.2.1, (padWord_inj h).ne hr.2.2.2.2.2.1, ?_⟩
  intro i
  by_cases hi : i.val < m
  · simpa [padWord, hi] using hr.2.2.2.2.2.2 (⟨i.val,hi⟩ : Fin m)
  · simp [padWord, hi]

theorem rectangle_of_table {L B : ℕ} (hL : 3*B+2 ≤ L)
    (f : Vertex L → Fin (2^B)) :
    ∃ a b c d, Rect a b c d ∧ f a = f b ∧ f a = f c ∧ f a = f d := by
  have hh : (B+1)+(2*B+1) ≤ L := by omega
  obtain ⟨a,b,c,d,hr,h1,h2,h3⟩ :=
    table_rectangle B (fun x => f (padWord hh x))
  exact ⟨_, _, _, _, padWord_rect hh hr, h1,h2,h3⟩

/-- Select a rectangle of words whose common-word edge tables agree. -/
theorem select_four {N j L : ℕ} (hL : 3 * tableBits j N + 2 ≤ L)
    (χ : Coloring N j L) (hs : ColorSym χ) (ha : StableAt χ) :
    ∃ w : Fin 4 → Vertex L, Function.Injective w ∧ Rect (w 0) (w 1) (w 2) (w 3) ∧
      ∀ x y a b u v, χ x a (w u) y b (w u) = χ x a (w v) y b (w v) := by
  classical
  have hc : Fintype.card (CodeIndex N j → Bool) = 2^(tableBits j N) := by
    rw [Fintype.card_fun, Fintype.card_bool, codeIndex_card]
  let e := Fintype.equivFinOfCardEq hc
  let f : Vertex L → Fin (2^(tableBits j N)) := fun z => e (tableAt χ z)
  obtain ⟨a,b,c,d,hr,h1,h2,h3⟩ := rectangle_of_table hL f
  let w : Fin 4 → Vertex L := ![a,b,c,d]
  have hi : Function.Injective w := by
    intro i j he
    have h₁ := hr.1
    have h₂ := hr.2.1
    have h₃ := hr.2.2.1
    have h₄ := hr.2.2.2.1
    have h₅ := hr.2.2.2.2.1
    have h₆ := hr.2.2.2.2.2.1
    fin_cases i <;> fin_cases j <;> simp [w] at he ⊢ <;> aesop
  have hw (i : Fin 4) : tableAt χ a = tableAt χ (w i) := by
    fin_cases i
    · rfl
    · exact e.injective h1
    · exact e.injective h2
    · exact e.injective h3
  refine ⟨w,hi,hr,?_⟩
  intro x y a' b' u v
  exact tableAt_sound hs ha ((hw u).symm.trans (hw v)) x y a' b'

end GrahamR
