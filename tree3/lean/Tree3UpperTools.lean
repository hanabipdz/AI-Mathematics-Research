import Tree3General

/-!
Upper-bound charging lemmas. These bridge part of the argument between
an actual bad sequence and the abstract dynamic-programming states.
The exhaustive classification and complete simulation are still open.
-/
namespace WeakTree3

-- Budget t is the first term's allowed number of vertices.
def BudgetBad {len : Nat} (t : Nat) (seq : Fin len → RootedTree) : Prop :=
  (∀ i, (seq i).n ≤ t+i.val) ∧
  (∀ i j, i < j → ¬ Embeds (seq i) (seq j))

theorem bad_iff_budget {len : Nat} (seq : Fin len → RootedTree) :
    BadSequence seq ↔ BudgetBad 4 seq := by
  unfold BadSequence BudgetBad
  simp only [Nat.add_comm]

-- Retaining a subsequence and precharging deleted terms is safe.
-- The index inequality is precisely the information needed about deletion.
theorem budget_subsequence {n k : Nat} {t d : Nat} {seq : Fin n → RootedTree}
    (hb : BudgetBad t seq) (f : Fin k → Fin n) (hf : StrictMono f)
    (hshift : ∀ i, (f i).val ≤ d+i.val) :
    BudgetBad (t+d) (seq ∘ f) := by
  constructor
  · intro i
    have h₁ := hb.1 (f i)
    have h₂ := hshift i
    change (seq (f i)).n ≤ t+d+i.val
    omega
  · intro i j hij
    exact hb.2 (f i) (f j) (hf hij)

-- Once a chain is selected, every later occurrence has a strictly smaller
-- parameter. Its total charge, including the first item, is t-d+1.
theorem descending_length (g : Nat → Nat) (n : Nat)
    (h : ∀ i : Nat, i < n → g (i+1) < g i) : g n+n ≤ g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h₁ := ih (fun i hi => h i (by omega))
      have h₂ := h n (by omega)
      omega

theorem chain_charge (g : Nat → Nat) (len d t : Nat)
    (hpos : 0 < len) (hcost : d+g 0 ≤ t)
    (hdesc : ∀ i : Nat, i+1 < len → g (i+1) < g i) :
    len ≤ t-d+1 := by
  have h := descending_length g (len-1) (by intro i hi; exact hdesc i (by omega))
  omega

theorem chain_after_bound (g : Nat → Nat) (len d t : Nat)
    (hpos : 0 < len) (hcost : d+g 0 ≤ t)
    (hdesc : ∀ i : Nat, i+1 < len → g (i+1) < g i) :
    t+len ≤ 2*t-d+1 := by
  have h := chain_charge g len d t hpos hcost hdesc
  omega

-- In a relaxed tuple order, the pivot forbids every coordinatewise larger
-- point. This is the first step of the fork move's finite charging proof.
structure ForkCode where
  h : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

namespace ForkCode

def cost (p : ForkCode) : Nat := 1+p.h+p.a+p.b

def le (p q : ForkCode) : Prop := p.h ≤ q.h ∧ p.a ≤ q.a ∧ p.b ≤ q.b

theorem pivot_forces_small_arm {p q : ForkCode} {t : Nat}
    (hp : p.cost ≤ t) (hh : p.h ≤ q.h) (hb : p.b ≤ q.b)
    (hbad : ¬ p.le q) : q.a < t-(1+p.h+p.b) := by
  unfold le at hbad
  unfold cost at hp
  omega

-- Within one (handle, short-arm) fibre the long arms are distinct.
-- The interval j ≤ a < A has at most A-j members. This proves the
-- cardinality bound used in every summand of Tree3Core.contribution.
theorem fibre_bound {n j A : Nat} (g : Fin n → Nat) (hi : Function.Injective g)
    (hlo : ∀ i, j ≤ g i) (hhi : ∀ i, g i < A) : n ≤ A-j := by
  let f : Fin n → Fin (A-j) := fun i => ⟨g i-j,by
    have h₁ := hlo i
    have h₂ := hhi i
    omega⟩
  have hf : Function.Injective f := by
    intro u v he
    apply hi
    have he' := congrArg Fin.val he
    change g u-j = g v-j at he'
    have hu := hlo u
    have hv := hlo v
    omega
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin] using hcard

theorem sumTerms_fibre_bound (A lo n : Nat) (c : Nat → Nat)
    (hc : ∀ i : Nat, i < n → c i ≤ A-(lo+i)) :
    sumBy c (List.range n) ≤ sumTerms A lo n := by
  -- Convert the sum over consecutive indices into the explicit recursion.
  have hsum : ∀ k : Nat, k ≤ n → sumBy c (List.range k) ≤ sumTerms A lo k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        have hprev := ih (by omega)
        have hnext := hc k (by omega)
        have hadd : ∀ xs ys : List Nat, sumBy c (xs++ys) = sumBy c xs + sumBy c ys := by
          intro xs ys
          induction xs with
          | nil => simp [sumBy]
          | cons x xs ihx => simp only [List.cons_append,sumBy,ihx]; omega
        rw [List.range_succ,hadd]
        simp only [sumBy,sumTerms]
        omega
  exact hsum n le_rfl

end ForkCode
end WeakTree3
