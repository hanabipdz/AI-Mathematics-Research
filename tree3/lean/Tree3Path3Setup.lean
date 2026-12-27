import Tree3Openings
import Tree3DegreeTools
import Tree3PairBound

/-! The five size-five, P4-free height-two shapes and the finite
enlargement of the second tree after P4. -/
set_option maxHeartbeats 6000000
namespace WeakTree3
namespace Path3Case

def parentCode5 (a b c : Nat)
    (ha : a < 2) (hb : b < 3) (hc : c < 4) : Openings.ParentCode 5 :=
  fun i =>
    if h0 : i.val = 0 then ⟨0, by omega⟩
    else if h1 : i.val = 1 then ⟨0, by omega⟩
    else if h2 : i.val = 2 then ⟨a, by omega⟩
    else if h3 : i.val = 3 then ⟨b, by omega⟩
    else ⟨c, by omega⟩

def canonA : RootedTree :=
  Openings.fromCode 5 (by decide)
    (parentCode5 0 0 0 (by decide) (by decide) (by decide))
def canonB : RootedTree :=
  Openings.fromCode 5 (by decide)
    (parentCode5 0 0 1 (by decide) (by decide) (by decide))
def canonC : RootedTree :=
  Openings.fromCode 5 (by decide)
    (parentCode5 0 1 2 (by decide) (by decide) (by decide))
def canonD : RootedTree :=
  Openings.fromCode 5 (by decide)
    (parentCode5 0 2 2 (by decide) (by decide) (by decide))
def canonE : RootedTree :=
  Openings.fromCode 5 (by decide)
    (parentCode5 1 1 1 (by decide) (by decide) (by decide))

def SecondCheck (n : Nat) (hn : 0 < n) : Prop :=
  ∀ p : Openings.ParentCode n,
    ¬ Openings.BEmb (Shape.path 3).tree (Openings.fromCode n hn p) →
      Openings.BEmb (Openings.fromCode n hn p) canonA ∨
      Openings.BEmb (Openings.fromCode n hn p) canonB ∨
      Openings.BEmb (Openings.fromCode n hn p) canonC ∨
      Openings.BEmb (Openings.fromCode n hn p) canonD ∨
      Openings.BEmb (Openings.fromCode n hn p) canonE

theorem secondCheck_small (n : Nat) (hn : 0 < n) (h : n ≤ 5) :
    SecondCheck n hn := by
  interval_cases n <;> unfold SecondCheck canonA canonB canonC canonD canonE <;>
    native_decide +revert

theorem second_expansion (T : RootedTree) (h : T.n ≤ 5)
    (hno : ¬ Embeds (Shape.path 3).tree T) :
    Embeds T canonA ∨ Embeds T canonB ∨ Embeds T canonC ∨
      Embeds T canonD ∨ Embeds T canonE := by
  have hc := secondCheck_small T.n T.nonempty h (Openings.codeOf T)
  rw [Openings.fromCode_codeOf] at hc
  have hh := hc (by rwa [Openings.bemb_iff])
  simpa only [Openings.bemb_iff] using hh

theorem canonA_noP4 : ¬ Embeds (Shape.path 3).tree canonA := by
  rw [← Openings.bemb_iff]; native_decide
theorem canonB_noP4 : ¬ Embeds (Shape.path 3).tree canonB := by
  rw [← Openings.bemb_iff]; native_decide
theorem canonC_noP4 : ¬ Embeds (Shape.path 3).tree canonC := by
  rw [← Openings.bemb_iff]; native_decide
theorem canonD_noP4 : ¬ Embeds (Shape.path 3).tree canonD := by
  rw [← Openings.bemb_iff]; native_decide
theorem canonE_noP4 : ¬ Embeds (Shape.path 3).tree canonE := by
  rw [← Openings.bemb_iff]; native_decide

end Path3Case
end WeakTree3
