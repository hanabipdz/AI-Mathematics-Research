import Tree3Openings
import Tree3BoundTools

/-! Canonical small shapes and finite normalization checks for the
four-vertex openings P4 and F(1,1,1). -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
namespace WeakTree3

/-- A five-vertex parent-numbered tree with root 0 and prescribed parents
of vertices 1,2,3,4. -/
def mkTree5 (p1 p2 p3 p4 : Nat) (h1 : p1 < 1) (h2 : p2 < 2)
    (h3 : p3 < 3) (h4 : p4 < 4) : RootedTree :=
  mkTree 5 (by decide)
    (fun v => if v = 1 then p1 else if v = 2 then p2 else
      if v = 3 then p3 else if v = 4 then p4 else 0)
    (by intro v hv h0; interval_cases v <;> simp_all)
    (by intro v hv hne
        interval_cases v <;> simp_all <;> omega)

-- eight rooted tree shapes of size at most four
def small1 : RootedTree := mkTree 1 (by decide) (fun _ => 0)
  (by intro v hv _; omega) (by intro v hv h; omega)
def small2 : RootedTree :=
  mkTree 2 (by decide) (fun _ => 0)
    (by intro v hv h0; interval_cases v <;> simp_all)
    (by intro v hv hne; interval_cases v <;> simp_all)
def small3a : RootedTree :=
  mkTree 3 (by decide) (fun v => if v = 2 then 1 else 0)
    (by intro v hv h0; interval_cases v <;> simp_all)
    (by intro v hv hne; interval_cases v <;> simp_all)
def small3b : RootedTree :=
  mkTree 3 (by decide) (fun _ => 0)
    (by intro v hv h0; interval_cases v <;> simp_all)
    (by intro v hv hne; interval_cases v <;> simp_all)
def small4a : RootedTree :=
  mkTree 4 (by decide) (fun v => if v = 3 then 2 else if v = 2 then 1 else 0)
    (by intro v hv h0; interval_cases v <;> simp_all)
    (by intro v hv hne; interval_cases v <;> simp_all)
def small4b : RootedTree :=
  mkTree 4 (by decide) (fun _ => 0)
    (by intro v hv h0; interval_cases v <;> simp_all)
    (by intro v hv hne; interval_cases v <;> simp_all)
def small4c : RootedTree :=
  mkTree 4 (by decide) (fun v => if v = 2 then 1 else if v = 3 then 1 else 0)
    (by intro v hv h0; interval_cases v <;> simp_all)
    (by intro v hv hne; interval_cases v <;> simp_all)
def small4d : RootedTree :=
  mkTree 4 (by decide) (fun v => if v = 3 then 1 else 0)
    (by intro v hv h0; interval_cases v <;> simp_all)
    (by intro v hv hne; interval_cases v <;> simp_all)

def smallList : List RootedTree :=
  [small1, small2, small3a, small3b, small4a, small4b, small4c, small4d]

-- The five canonical P4-free five-vertex trees (root-child degree partitions)
def canonP4_1 : RootedTree :=
  mkTree5 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
def canonP4_2 : RootedTree :=
  mkTree5 0 0 1 1 (by decide) (by decide) (by decide) (by decide)
def canonP4_3 : RootedTree :=
  mkTree5 0 0 1 2 (by decide) (by decide) (by decide) (by decide)
def canonP4_4 : RootedTree :=
  mkTree5 0 0 0 1 (by decide) (by decide) (by decide) (by decide)
def canonP4_5 : RootedTree :=
  mkTree5 0 0 0 0 (by decide) (by decide) (by decide) (by decide)

def canonP4List : List RootedTree :=
  [canonP4_1, canonP4_2, canonP4_3, canonP4_4, canonP4_5]

-- The five canonical F(1,1,1)-free five-vertex trees (spider arm partitions)
def canonF1 : RootedTree := (Shape.path 4).tree
def canonF2 : RootedTree := canonP4_5
def canonF3 : RootedTree :=
  mkTree5 0 1 0 0 (by decide) (by decide) (by decide) (by decide)
def canonF4 : RootedTree :=
  mkTree5 0 1 2 0 (by decide) (by decide) (by decide) (by decide)
def canonF5 : RootedTree :=
  mkTree5 0 1 0 3 (by decide) (by decide) (by decide) (by decide)

def canonFList : List RootedTree :=
  [canonF1, canonF2, canonF3, canonF4, canonF5]

def hits (T : RootedTree) (l : List RootedTree) : Bool :=
  l.any (fun s => decide (Openings.BEmb T s))

def mutualHits (T : RootedTree) (l : List RootedTree) : Bool :=
  l.any (fun s => decide (Openings.BEmb T s ∧ Openings.BEmb s T))

theorem hits_spec {T : RootedTree} {l : List RootedTree} (h : hits T l = true) :
    ∃ s ∈ l, Embeds T s := by
  obtain ⟨s, hs, hb⟩ := List.any_eq_true.mp h
  exact ⟨s, hs, (Openings.bemb_iff _ _).mp (of_decide_eq_true hb)⟩

theorem mutualHits_spec {T : RootedTree} {l : List RootedTree}
    (h : mutualHits T l = true) :
    ∃ s ∈ l, Embeds T s ∧ Embeds s T := by
  obtain ⟨s, hs, hb⟩ := List.any_eq_true.mp h
  have hh : Openings.BEmb T s ∧ Openings.BEmb s T := of_decide_eq_true hb
  exact ⟨s, hs, (Openings.bemb_iff _ _).mp hh.1, (Openings.bemb_iff _ _).mp hh.2⟩

def SmallCheck (n : Nat) (hn : 0 < n) : Prop :=
  ∀ p : Openings.ParentCode n, mutualHits (Openings.fromCode n hn p) smallList = true

theorem smallCheck_small (n : Nat) (hn : 0 < n) (h : n ≤ 4) : SmallCheck n hn := by
  interval_cases n <;> unfold SmallCheck <;> native_decide +revert

theorem smallTree_equiv (T : RootedTree) (hT : T.n ≤ 4) :
    ∃ s ∈ smallList, Embeds T s ∧ Embeds s T := by
  have hc := smallCheck_small T.n T.nonempty hT (Openings.codeOf T)
  rw [Openings.fromCode_codeOf] at hc
  exact mutualHits_spec hc

def P4Check (n : Nat) (hn : 0 < n) : Prop :=
  ∀ p : Openings.ParentCode n,
    ¬ Openings.BEmb (Shape.path 3).tree (Openings.fromCode n hn p) →
    hits (Openings.fromCode n hn p) canonP4List = true

theorem p4Check_small (n : Nat) (hn : 0 < n) (h : n ≤ 5) : P4Check n hn := by
  interval_cases n <;> unfold P4Check <;> native_decide +revert

theorem canonP4_embed (T : RootedTree) (hT : T.n ≤ 5)
    (hp4 : ¬ Embeds (Shape.path 3).tree T) :
    ∃ s ∈ canonP4List, Embeds T s := by
  have hc := p4Check_small T.n T.nonempty hT (Openings.codeOf T)
  rw [Openings.fromCode_codeOf] at hc
  exact hits_spec (hc (fun he => hp4 ((Openings.bemb_iff _ _).mp he)))

def F111Check (n : Nat) (hn : 0 < n) : Prop :=
  ∀ p : Openings.ParentCode n,
    ¬ Openings.BEmb (Shape.fork 1 1 1).tree (Openings.fromCode n hn p) →
    hits (Openings.fromCode n hn p) canonFList = true

theorem f111Check_small (n : Nat) (hn : 0 < n) (h : n ≤ 5) : F111Check n hn := by
  interval_cases n <;> unfold F111Check <;> native_decide +revert

theorem canonF111_embed (T : RootedTree) (hT : T.n ≤ 5)
    (hf : ¬ Embeds (Shape.fork 1 1 1).tree T) :
    ∃ s ∈ canonFList, Embeds T s := by
  have hc := f111Check_small T.n T.nonempty hT (Openings.codeOf T)
  rw [Openings.fromCode_codeOf] at hc
  exact hits_spec (hc (fun he => hf ((Openings.bemb_iff _ _).mp he)))

end WeakTree3
