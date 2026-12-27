import Tree3ThinBranches

/-! A coordinate description of the trees avoiding the first three
patterns in the F(1,2,2) opening. -/
set_option maxHeartbeats 5000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3
namespace Thin122

inductive Code where
  | fork (p : ForkCode)
  | one (a c : Nat)
  | two (a b : Nat)
  deriving DecidableEq, Repr

namespace Code

def cost : Code → Nat
  | .fork p => p.cost
  | .one a c => 3+a+c
  | .two a b => 5+a+b

def le : Code → Code → Prop
  | .fork p, .fork q => p.le q
  | .one a c, .one b d => a ≤ b ∧ c ≤ d
  | .two a b, .two c d => a ≤ c ∧ b ≤ d
  | _,_ => False

end Code

def Represents (T : RootedTree) : Code → Prop
  | .fork p => T.Represents p ∧ p.h = 0
  | .one a c => ∃ D : RootedTree.RootSplit T,
      D.A.H.card = 1 ∧ D.A.L.card = a ∧ D.A.R.card = 1 ∧
      D.B.H.card = c ∧ D.B.L.card = 0 ∧ D.B.R.card = 0
  | .two a b => ∃ D : RootedTree.RootSplit T,
      D.A.H.card = 1 ∧ D.A.L.card = a ∧ D.A.R.card = 1 ∧
      D.B.H.card = 1 ∧ D.B.L.card = b ∧ D.B.R.card = 1 ∧ b ≤ a

theorem cost_eq {T : RootedTree} {p : Code} (h : Represents T p) :
    p.cost = T.n := by
  cases p with
  | fork p => exact h.1.2.1
  | one a c =>
    obtain ⟨D,h1,h2,h3,h4,h5,h6⟩ := h
    have hh := D.size_eq
    change 3+a+c = T.n
    omega
  | two a b =>
    obtain ⟨D,h1,h2,h3,h4,h5,h6,h7⟩ := h
    have hh := D.size_eq
    change 5+a+b = T.n
    omega

theorem embeds {S T : RootedTree} {p q : Code}
    (hp : Represents S p) (hq : Represents T q) (h : p.le q) :
    Embeds S T := by
  cases p with
  | fork p =>
    cases q with
    | fork q =>
      exact embeds_trans hp.1.2.2.1
        (embeds_trans (ForkCode.le_embeds hp.1.1 hq.1.1 h) hq.1.2.2.2)
    | one a c => exact False.elim h
    | two a b => exact False.elim h
  | one a c =>
    cases q with
    | fork q => exact False.elim h
    | two b d => exact False.elim h
    | one b d =>
      obtain ⟨D,d1,d2,d3,d4,d5,d6⟩ := hp
      obtain ⟨E,e1,e2,e3,e4,e5,e6⟩ := hq
      change a ≤ b ∧ c ≤ d at h
      exact D.embeds_of_counts E (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
  | two a b =>
    cases q with
    | fork q => exact False.elim h
    | one c d => exact False.elim h
    | two c d =>
      obtain ⟨D,d1,d2,d3,d4,d5,d6,d7⟩ := hp
      obtain ⟨E,e1,e2,e3,e4,e5,e6,e7⟩ := hq
      change a ≤ c ∧ b ≤ d at h
      exact D.embeds_of_counts E (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)

theorem one_of_spoke {T : RootedTree} (P : T.Spoke T.n) (hr : P.R.card = 1)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hu : ∀ z, z ≠ T.root → T.Branch z → z = P.w) :
    ∃ p, Represents T p := by
  let D := P.splitWithOutside hs hf hu
  refine ⟨.one P.L.card P.outside.card,D,?_,?_,?_,?_,?_,?_⟩
  · change ({P.w} : Finset _).card = 1
    simp
  · rfl
  · exact hr
  · rfl
  · rfl
  · rfl

theorem two_of_spokes {T : RootedTree} (P Q : T.Spoke T.n)
    (hp : P.R.card = 1) (hq : Q.R.card = 1)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hn : P.w ≠ Q.w) (ho : Q.L.card ≤ P.L.card) :
    ∃ p, Represents T p := by
  let D := RootedTree.RootSplit.ofSpokes P Q hs hf hn
  refine ⟨.two P.L.card Q.L.card,D,?_,?_,?_,?_,?_,?_,ho⟩
  · change ({P.w} : Finset _).card = 1
    simp
  · rfl
  · exact hp
  · change ({Q.w} : Finset _).card = 1
    simp
  · rfl
  · exact hq

theorem classify (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 1 2 2).tree T) :
    ∃ p, Represents T p := by
  classical
  by_cases hw : ∃ w, w ≠ T.root ∧ T.Branch w
  · obtain ⟨w,hw0,hw⟩ := hw
    obtain ⟨P,hp,hpr⟩ := T.thin_spoke_exists hs hf hg hw hw0
    by_cases hz : ∃ z, z ≠ T.root ∧ T.Branch z ∧ z ≠ P.w
    · obtain ⟨z,hz0,hz,hn⟩ := hz
      obtain ⟨Q,hq,hqr⟩ := T.thin_spoke_exists hs hf hg hz hz0
      have hn' : P.w ≠ Q.w := by
        have hsym := Ne.symm hn
        simpa [hp,hq] using hsym
      by_cases ho : Q.L.card ≤ P.L.card
      · exact two_of_spokes P Q hpr hqr hs hf hn' ho
      · exact two_of_spokes Q P hqr hpr hs hf hn'.symm (by omega)
    · apply one_of_spoke P hpr hs hf
      intro z hz0 hb
      by_contra hn
      exact hz ⟨z,hz0,hb,hn⟩
  · obtain ⟨p,hp,hh⟩ := T.fork_of_no_nonroot_branch hs hw
    exact ⟨.fork p,hp,hh⟩

end Thin122
end WeakTree3
