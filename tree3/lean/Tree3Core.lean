import Mathlib

/-!
# Weak tree(3): finite-state upper-bound certificates
AI research attribution: OpenAI (ChatGPT).

This formalizes the numerical recurrence, not the rooted-tree case reduction.
No claim that the conjecture is proved follows from the recurrence alone.
-/

namespace WeakTree3

structure State where
  caps : List (Option Nat) -- none = infinity; some c = b < c
  chains : List Nat
  deriving DecidableEq, Repr

inductive Move where
  | chain (i : Nat)
  | fork (h b : Nat)
  deriving DecidableEq, Repr

def initial (mins chains : List Nat) : State :=
  ⟨List.replicate mins.length none, chains⟩

def limit (cap : Option Nat) (a : Nat) : Nat :=
  match cap with
  | none => a
  | some c => min c a

theorem limit_mono (cap : Option Nat) {a b : Nat} (hab : a ≤ b) :
    limit cap a ≤ limit cap b := by
  cases cap with
  | none => exact hab
  | some c => simp only [limit]; omega

-- Sum of A-(lo+i), for 0 <= i < n. No iteration through huge unused budgets.
def sumTerms (A lo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumTerms A lo n + (A - (lo+n))

theorem sumTerms_mono_A {A A' : Nat} (ha : A ≤ A') (lo n : Nat) :
    sumTerms A lo n ≤ sumTerms A' lo n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTerms]; omega

theorem sumTerms_mono_n (A lo n k : Nat) (hn : n ≤ k) :
    sumTerms A lo n ≤ sumTerms A lo k := by
  induction k with
  | zero =>
      have he : n = 0 := by omega
      subst n
      exact Nat.le_refl _
  | succ k ih =>
      by_cases hk : n ≤ k
      · have hh := ih hk
        simp only [sumTerms]
        omega
      · have he : n = k+1 := by omega
        subst n
        exact Nat.le_refl _

def contribution (A lo : Nat) (cap : Option Nat) : Nat :=
  sumTerms A lo (limit cap A - lo)

theorem contribution_mono {A A' : Nat} (ha : A ≤ A') (lo : Nat)
    (cap : Option Nat) : contribution A lo cap ≤ contribution A' lo cap := by
  unfold contribution
  have hh := limit_mono cap ha
  exact le_trans (sumTerms_mono_A ha lo (limit cap A - lo))
    (sumTerms_mono_n A' lo (limit cap A - lo) (limit cap A' - lo) (by omega))

def sumBy (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | q::qs => f q + sumBy f qs

theorem sumBy_mono {f g : Nat → Nat} (h : ∀ q, f q ≤ g q) (qs : List Nat) :
    sumBy f qs ≤ sumBy g qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [sumBy]; have hh := h q; omega

def chainMoves (s : State) (t : Nat) : List Move :=
  ((List.range s.chains.length).filter (fun i => decide (s.chains.getD i 0 ≤ t))).map Move.chain

def forkMovesAt (mins : List Nat) (s : State) (t h : Nat) : List Move :=
  ((List.range (limit (s.caps.getD h none) ((t-(1+h))/2+1))).filter
    (fun b => decide (mins.getD h 0 ≤ b ∧ 1+h+2*b ≤ t))).map (Move.fork h)

def moves (mins : List Nat) (s : State) (t : Nat) : List Move :=
  chainMoves s t ++ (List.range mins.length).flatMap (forkMovesAt mins s t)

theorem chainMoves_mono (s : State) {t u : Nat} (htu : t ≤ u) {m : Move}
    (hm : m ∈ chainMoves s t) : m ∈ chainMoves s u := by
  unfold chainMoves at hm ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hir, hid⟩ := List.mem_filter.mp hi
  have hcost : s.chains.getD i 0 ≤ t := of_decide_eq_true hid
  apply List.mem_map.mpr
  exact ⟨i, List.mem_filter.mpr ⟨hir, decide_eq_true (le_trans hcost htu)⟩, rfl⟩

theorem forkMovesAt_mono (mins : List Nat) (s : State) (h : Nat)
    {t u : Nat} (htu : t ≤ u) {m : Move}
    (hm : m ∈ forkMovesAt mins s t h) : m ∈ forkMovesAt mins s u h := by
  unfold forkMovesAt at hm ⊢
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hbr, hbd⟩ := List.mem_filter.mp hb
  have hcond : mins.getD h 0 ≤ b ∧ 1+h+2*b ≤ t := of_decide_eq_true hbd
  have hlim : (t-(1+h))/2+1 ≤ (u-(1+h))/2+1 := by omega
  have hbLt := List.mem_range.mp hbr
  have hnew : b < limit (s.caps.getD h none) ((u-(1+h))/2+1) :=
    lt_of_lt_of_le hbLt (limit_mono _ hlim)
  apply List.mem_map.mpr
  refine ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hnew, ?_⟩, rfl⟩
  exact decide_eq_true ⟨hcond.1, le_trans hcond.2 htu⟩

theorem moves_mono (mins : List Nat) (s : State) {t u : Nat}
    (htu : t ≤ u) {m : Move} (hm : m ∈ moves mins s t) : m ∈ moves mins s u := by
  unfold moves at hm ⊢
  rcases List.mem_append.mp hm with hc | hf
  · exact List.mem_append.mpr (Or.inl (chainMoves_mono s htu hc))
  · obtain ⟨h, hh, hmem⟩ := List.mem_flatMap.mp hf
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨h, hh, forkMovesAt_mono mins s h htu hmem⟩))

def dest (mins : List Nat) (s : State) : Move → State
  | .chain i => ⟨s.caps, s.chains.take i ++ s.chains.drop (i+1)⟩
  | .fork h b => ⟨(List.range mins.length).map (fun q =>
      if h ≤ q then some (max (mins.getD q 0) (limit (s.caps.getD q none) b))
      else s.caps.getD q none), s.chains⟩

def after (mins : List Nat) (s : State) (t : Nat) : Move → Nat
  | .chain i => 2*t - s.chains.getD i 0 + 1
  | .fork h b =>
      let A := t-(1+h+b)
      t+1 + sumBy (fun q => if h ≤ q then
        contribution A (max (mins.getD q 0) b) (s.caps.getD q none) else 0)
        (List.range mins.length)

theorem after_mono (mins : List Nat) (s : State) {t u : Nat}
    (htu : t ≤ u) (m : Move) : after mins s t m ≤ after mins s u m := by
  cases m with
  | chain i => simp only [after]; omega
  | fork h b =>
      simp only [after]
      have ha : t-(1+h+b) ≤ u-(1+h+b) := by omega
      have hs := sumBy_mono (f := fun q => if h ≤ q then
          contribution (t-(1+h+b)) (max (mins.getD q 0) b) (s.caps.getD q none) else 0)
        (g := fun q => if h ≤ q then
          contribution (u-(1+h+b)) (max (mins.getD q 0) b) (s.caps.getD q none) else 0)
        (by intro q; split <;> first | exact contribution_mono ha _ _ | exact Nat.le_refl _)
        (List.range mins.length)
      omega

structure Entry where
  state : State
  budget : Nat
  deriving DecidableEq, Repr

def covers (cert : List Entry) (s : State) (t : Nat) : Bool :=
  cert.any (fun e => decide (e.state = s ∧ t ≤ e.budget))

def closed (mins : List Nat) (cert : List Entry) (bound : Nat) : Bool :=
  cert.all (fun e => decide (e.budget ≤ bound) &&
    (moves mins e.state e.budget).all (fun m =>
      covers cert (dest mins e.state m) (after mins e.state e.budget m)))

theorem covers_spec (cert : List Entry) (s : State) (t : Nat) :
    covers cert s t = true ↔ ∃ e ∈ cert, e.state = s ∧ t ≤ e.budget := by
  simp [covers, List.any_eq_true]

theorem closed_spec (mins : List Nat) (cert : List Entry) (bound : Nat)
    (hc : closed mins cert bound = true) (e : Entry) (he : e ∈ cert) :
    e.budget ≤ bound ∧ ∀ m ∈ moves mins e.state e.budget,
      covers cert (dest mins e.state m) (after mins e.state e.budget m) = true := by
  unfold closed at hc
  have h := List.all_eq_true.mp hc e he
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using h

-- A run is deliberately permissive: each transition may charge less than
-- its allowed budget increment. It is not a run of rooted trees yet.
inductive Run (mins : List Nat) (s0 : State) (t0 : Nat) : State → Nat → Prop
  | start : Run mins s0 t0 s0 t0
  | step {s t} (prev : Run mins s0 t0 s t) (m : Move)
      (hm : m ∈ moves mins s t) (v : Nat) (hv : v ≤ after mins s t m) :
      Run mins s0 t0 (dest mins s m) v

theorem run_covered (mins : List Nat) (cert : List Entry) (bound : Nat)
    (hc : closed mins cert bound = true) {s0 : State} {t0 : Nat}
    (hi : covers cert s0 t0 = true) {s : State} {t : Nat}
    (hr : Run mins s0 t0 s t) : covers cert s t = true := by
  induction hr with
  | start => exact hi
  | @step s t prev m hm v hv ih =>
      obtain ⟨e, he, hes, hte⟩ := (covers_spec cert s t).mp ih
      have hm' : m ∈ moves mins e.state e.budget := by
        rw [hes]
        exact moves_mono mins s hte hm
      have hc' := (closed_spec mins cert bound hc e he).2 m hm'
      obtain ⟨f, hf, hfs, hfb⟩ := (covers_spec cert _ _).mp hc'
      apply (covers_spec cert _ _).mpr
      refine ⟨f, hf, ?_, ?_⟩
      · simpa only [hes] using hfs
      · have hmono := after_mono mins s hte m
        rw [hes] at hfb
        exact le_trans hv (le_trans hmono hfb)

theorem run_bound (mins : List Nat) (cert : List Entry) (bound : Nat)
    (hc : closed mins cert bound = true) {s0 : State} {t0 : Nat}
    (hi : covers cert s0 t0 = true) {s : State} {t : Nat}
    (hr : Run mins s0 t0 s t) : t ≤ bound := by
  obtain ⟨e, he, _, ht⟩ := (covers_spec cert s t).mp (run_covered mins cert bound hc hi hr)
  exact le_trans ht (closed_spec mins cert bound hc e he).1

-- Explicit lower-bound arithmetic, separate from tree-embedding claims.
def forkRound (h t : Nat) : Nat :=
  let k := (t-(1+h))/2
  (List.range k).foldl (fun u i => 2*u-h-2*(k-i)) t

theorem lower_budget_arithmetic :
    forkRound 2 7 = 12 ∧ forkRound 1 12 = 95 ∧
    forkRound 0 95 = 422212465065982 ∧
    2 * forkRound 0 95 - 4 = 3 * 2^48 - 8 := by native_decide

theorem target_value : 3 * 2^48 - 8 = (844424930131960 : Nat) := by native_decide

end WeakTree3
