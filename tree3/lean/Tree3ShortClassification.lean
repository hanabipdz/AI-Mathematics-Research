import Tree3SplitConstruction

/-! Codes for trees avoiding the three patterns of the F(1,3,1)
opening. A regular code is simulated by one fork layer and three chains.
The remaining trees have two short nonroot forks. -/
set_option maxHeartbeats 6000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3

namespace RootedTree

theorem nonroot_branch_of_F111 (T : RootedTree)
    (h : Embeds (Shape.fork 1 1 1).tree T) :
    ∃ w, w ≠ T.root ∧ T.Branch w := by
  obtain ⟨f,hi,hf⟩ := h
  let S := (Shape.fork 1 1 1).tree
  let w : Fin S.n := ⟨1,by decide⟩
  have hw : (Shape.fork 1 1 1).BranchAt w :=
    Shape.fork_branch 1 1 1 (by decide) (by decide)
  obtain ⟨x,y,hx,hy,hl⟩ := hw
  have hb : T.Branch (f w) :=
    ⟨f x,f y,fun he => hx (hi he),fun he => hy (hi he),hf _ _ _ hl⟩
  have hr : Ancestor T (f S.root) (f w) :=
    (hf _ _ _ (S.lca_self (S.root_ancestor w))).2.1
  refine ⟨f w,?_,hb⟩
  intro he
  have he' : f S.root = f w := T.ancestor_antisymm hr (by
    rw [he]; exact T.root_ancestor _)
  have hh := congrArg Fin.val (hi he')
  change 0 = 1 at hh
  omega

theorem fork_of_no_nonroot_branch (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hn : ¬ ∃ w, w ≠ T.root ∧ T.Branch w) :
    ∃ p : ForkCode, T.Represents p ∧ p.h = 0 := by
  have hq : ¬ Embeds Shape.q.tree T := by
    intro h
    obtain ⟨w,x,hw,hb,_⟩ := T.Q_branch_witness h
    exact hn ⟨w,hw,hb⟩
  obtain ⟨p,hp⟩ := T.forbidden_star_q_representation hs hq
  refine ⟨p,hp,?_⟩
  by_cases hb : p.b = 0
  · exact hp.1.2 hb
  by_contra hh
  have he : Embeds (Shape.fork 1 1 1).tree p.shape.tree := by
    simpa only [ForkCode.shape,hb,if_false] using
      (Shape.fork_embedding_sufficient (by omega : 1 ≤ p.h)
        (by have := hp.1.1; omega : 1 ≤ p.a) (by omega : 1 ≤ p.b))
  exact hn (T.nonroot_branch_of_F111 (embeds_trans he hp.2.2.2))

end RootedTree

def shortPairKey (a b : Nat) : Nat :=
  if a=2 then 0 else if a=3 then (if b=2 then 1 else 2)
  else if b=2 then 3 else if b=3 then 4 else 5

theorem shortPairKey_lt (a b : Nat) : shortPairKey a b < 6 := by
  unfold shortPairKey
  split_ifs <;> omega

theorem shortPairKey_inj {a b c d : Nat}
    (ha : 2 ≤ a ∧ a ≤ 4) (hb : 2 ≤ b ∧ b ≤ a)
    (hc : 2 ≤ c ∧ c ≤ 4) (hd : 2 ≤ d ∧ d ≤ c)
    (he : shortPairKey a b = shortPairKey c d) : a=c ∧ b=d := by
  unfold shortPairKey at he
  split_ifs at he <;> omega

-- The sum of the two sorted lengths in {1,2} determines them.
theorem shortArms_inj {a b c d : Nat}
    (ha : 1 ≤ b ∧ b ≤ a ∧ a ≤ 2) (hc : 1 ≤ d ∧ d ≤ c ∧ c ≤ 2)
    (he : a+b=c+d) : a=c ∧ b=d := by omega

namespace Short131

def Regular (T : RootedTree) : Mixed.Item → Prop
  | .fork p => T.Represents p ∧ p.h = 0
  | .chain d c => ∃ D : RootedTree.RootSplit T,
      D.A.H.card = 1 ∧
      (1 ≤ D.A.R.card ∧ D.A.R.card ≤ D.A.L.card ∧ D.A.L.card ≤ 2) ∧
      D.B.L.card = 0 ∧ D.B.R.card = 0 ∧
      d = 2+D.A.L.card+D.A.R.card ∧ c = D.B.H.card

def Exceptional (T : RootedTree) (k : Fin 6) : Prop :=
  ∃ D : RootedTree.RootSplit T,
    D.A.H.card = 1 ∧ D.B.H.card = 1 ∧
    (1 ≤ D.A.R.card ∧ D.A.R.card ≤ D.A.L.card ∧ D.A.L.card ≤ 2) ∧
    (1 ≤ D.B.R.card ∧ D.B.R.card ≤ D.B.L.card ∧ D.B.L.card ≤ 2) ∧
    D.B.L.card+D.B.R.card ≤ D.A.L.card+D.A.R.card ∧
    shortPairKey (D.A.L.card+D.A.R.card) (D.B.L.card+D.B.R.card) = k.val

theorem regular_cost {T : RootedTree} {x : Mixed.Item} (hx : Regular T x) :
    x.cost = T.n := by
  cases x with
  | fork p => exact hx.1.2.1
  | chain d c =>
    obtain ⟨D,ha,_,hl,hr,rfl,rfl⟩ := hx
    have hh := D.size_eq
    change 2+D.A.L.card+D.A.R.card+D.B.H.card = T.n
    omega

theorem regular_allowed {T : RootedTree} {x : Mixed.Item} (hx : Regular T x) :
    x.Allowed [0] (initial [0] [4,5,6]) := by
  cases x with
  | fork p =>
    have hh := hx.2
    have hb := hx.1.1
    have hallowed : ForkCode.Allowed [0] (initial [0] [4,5,6]) p := by
      unfold ForkCode.Allowed
      have hph : p.h = 0 := by omega
      rw [hph]
      simp only [List.length_singleton, Nat.zero_lt_one, List.getD_cons_zero,
        Nat.zero_le, true_and]
      refine ⟨hb.1, ?_⟩
      intro c hc
      simp [initial] at hc
    change ForkCode.Allowed [0] (initial [0] [4,5,6]) p
    exact hallowed
  | chain d c =>
    obtain ⟨D,ha,hh,hl,hr,hd,hc⟩ := hx
    change d ∈ [4,5,6]
    simp only [List.mem_cons,List.mem_singleton]
    omega

theorem regular_embeds {S T : RootedTree} {x y : Mixed.Item}
    (hx : Regular S x) (hy : Regular T y) (h : x.le y) : Embeds S T := by
  cases x with
  | fork p =>
    cases y with
    | fork q =>
      exact embeds_trans hx.1.2.2.1
        (embeds_trans (ForkCode.le_embeds hx.1.1 hy.1.1 h) hy.1.2.2.2)
    | chain d c => exact False.elim h
  | chain d c =>
    cases y with
    | fork q => exact False.elim h
    | chain e j =>
      obtain ⟨D,dh,dl,db,dr,hd,hc⟩ := hx
      obtain ⟨E,eh,el,eb,er,he,hj⟩ := hy
      have hde : d=e := h.1
      have hcj : c≤j := h.2
      obtain ⟨ha,hb⟩ := shortArms_inj dl el (by omega)
      exact D.embeds_of_counts E (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)

theorem exceptional_embeds {S T : RootedTree} {k : Fin 6}
    (hs : Exceptional S k) (ht : Exceptional T k) : Embeds S T := by
  obtain ⟨D,dh,di,dl,dr,ds,dk⟩ := hs
  obtain ⟨E,eh,ei,el,er,es,ek⟩ := ht
  have hh := shortPairKey_inj
    (show 2 ≤ D.A.L.card+D.A.R.card ∧ D.A.L.card+D.A.R.card ≤ 4 by omega)
    (show 2 ≤ D.B.L.card+D.B.R.card ∧
      D.B.L.card+D.B.R.card ≤ D.A.L.card+D.A.R.card by omega)
    (show 2 ≤ E.A.L.card+E.A.R.card ∧ E.A.L.card+E.A.R.card ≤ 4 by omega)
    (show 2 ≤ E.B.L.card+E.B.R.card ∧
      E.B.L.card+E.B.R.card ≤ E.A.L.card+E.A.R.card by omega)
    (dk.trans ek.symm)
  obtain ⟨ha,hb⟩ := shortArms_inj dl el hh.1
  obtain ⟨hc,hd⟩ := shortArms_inj dr er hh.2
  exact D.embeds_of_counts E (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem regular_of_spoke {T : RootedTree} (P : T.Spoke)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hu : ∀ z, z ≠ T.root → T.Branch z → z = P.w) :
    ∃ x, Regular T x := by
  classical
  let D := P.splitWithOutside hs hf hu
  refine ⟨.chain (2+P.L.card+P.R.card) P.outside.card,D,?_,?_,?_,?_,?_,?_⟩
  · change ({P.w} : Finset _).card = 1
    simp
  · have := P.lp
    have := P.rp
    have := P.sorted
    have := P.lsmall
    change 1 ≤ P.R.card ∧ P.R.card ≤ P.L.card ∧ P.L.card ≤ 2
    omega
  · rfl
  · rfl
  · rfl
  · rfl

theorem exceptional_of_spokes {T : RootedTree} (P Q : T.Spoke)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hn : P.w ≠ Q.w) (ho : Q.L.card+Q.R.card ≤ P.L.card+P.R.card) :
    ∃ k, Exceptional T k := by
  classical
  let D := RootedTree.RootSplit.ofSpokes P Q hs hf hn
  let k : Fin 6 := ⟨shortPairKey (P.L.card+P.R.card) (Q.L.card+Q.R.card),
    shortPairKey_lt _ _⟩
  refine ⟨k,D,?_,?_,?_,?_,?_,?_⟩
  · change ({P.w} : Finset _).card = 1
    simp
  · change ({Q.w} : Finset _).card = 1
    simp
  · exact ⟨P.rp,P.sorted,P.lsmall⟩
  · exact ⟨Q.rp,Q.sorted,Q.lsmall⟩
  · exact ho
  · rfl

theorem classify (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 1 3 1).tree T) :
    (∃ x, Regular T x) ∨ ∃ k, Exceptional T k := by
  classical
  by_cases hw : ∃ w, w ≠ T.root ∧ T.Branch w
  · obtain ⟨w,hw0,hw⟩ := hw
    obtain ⟨P,hp⟩ := T.short_spoke_exists hs hf hg hw hw0
    by_cases hz : ∃ z, z ≠ T.root ∧ T.Branch z ∧ z ≠ P.w
    · obtain ⟨z,hz0,hz,hn⟩ := hz
      obtain ⟨Q,hq⟩ := T.short_spoke_exists hs hf hg hz hz0
      have hpq : P.w ≠ Q.w := by
        have hsym := Ne.symm hn
        simpa [hp,hq] using hsym
      right
      by_cases ho : Q.L.card+Q.R.card ≤ P.L.card+P.R.card
      · exact exceptional_of_spokes P Q hs hf hpq ho
      · exact exceptional_of_spokes Q P hs hf (Ne.symm hpq) (by omega)
    · left
      apply regular_of_spoke P hs hf
      intro z hz0 hb
      by_contra hn
      exact hz ⟨z,hz0,hb,hn⟩
  · left
    obtain ⟨p,hp,hh⟩ := T.fork_of_no_nonroot_branch hs hw
    exact ⟨.fork p,hp,hh⟩

end Short131
end WeakTree3
