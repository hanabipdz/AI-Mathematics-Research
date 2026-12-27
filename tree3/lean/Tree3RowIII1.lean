import Tree3Double

/-! Row III-1. The numerical simulation is shared with row II-1, but
layer 2 now represents C(a,b,1), NOT F(2,a,b). The classification
obligation is kept separate from the proven conditional interface. -/
namespace WeakTree3
namespace ForkCode

def III1Tree (p : ForkCode) : RootedTree :=
  if p.h = 2 then Double.tree p.a p.b 1 else p.shape.tree

def III1Valid (p : ForkCode) : Prop := p.genuine ∧ p.h ≤ 2

theorem III1Tree_size (p : ForkCode) (hp : p.III1Valid) : p.III1Tree.n = p.cost := by
  unfold III1Tree
  split_ifs with h
  · change Double.size p.a p.b 1 = p.cost
    unfold Double.size cost; omega
  · exact shape_cost p hp.1

theorem III1_le_embeds {p q : ForkCode} (hp : p.III1Valid) (hq : q.III1Valid)
    (hle : p.le q) : Embeds p.III1Tree q.III1Tree := by
  obtain ⟨hh,ha,hb⟩ := hle
  have hp2 := hp.2; have hq2 := hq.2
  by_cases hq' : q.h = 2
  · by_cases hp' : p.h = 2
    · simpa [III1Tree,hp',hq'] using
        (Double.double_embedding (c := 1) (C := 1) ha hb le_rfl)
    · have hsmall : p.h ≤ 1 := by omega
      by_cases hp0 : p.b = 0
      · have he : Embeds (Shape.path p.a).tree (Shape.fork 0 q.a q.b).tree :=
          Shape.path_into_fork (by omega : p.a ≤ 0+q.a)
        have ht : Embeds (Shape.fork 0 q.a q.b).tree (Double.tree q.a q.b 1) :=
          Double.fork_into_double (by decide : 0 ≤ 1) le_rfl le_rfl
        simpa [III1Tree,hp',hq',shape,hp0] using embeds_trans he ht
      · simpa [III1Tree,hp',hq',shape,hp0] using
          (Double.fork_into_double (c := 1) hsmall ha hb)
  · have hp' : p.h ≠ 2 := by omega
    simpa [III1Tree,hp',hq'] using le_embeds hp.1 hq.1 ⟨hh,ha,hb⟩

end ForkCode
namespace RootedTree

def III1Represents (T : RootedTree) (p : ForkCode) : Prop :=
  p.III1Valid ∧ p.cost = T.n ∧ Embeds T p.III1Tree ∧ Embeds p.III1Tree T

-- The structural theorem still to connect to the canonical representation.
def III1Classification : Prop := ∀ T : RootedTree,
  ¬ Embeds Shape.star3.tree T → ¬ Embeds (Shape.fork 2 1 1).tree T →
  ¬ Embeds (Double.tree 1 1 2) T → ∃ p, T.III1Represents p

-- The part of the classification with at most two leaves is already
-- reducible to the V4 theorem. No extra assumption beyond avoiding Q.
theorem III1_representation_noQ (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hq : ¬ Embeds Shape.q.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) : ∃ p, T.III1Represents p := by
  obtain ⟨p,hp⟩ := T.forbidden_star_q_representation hs hq
  have hh : p.h ≤ 1 := by
    by_cases hb : p.b = 0
    · have h := hp.1.2 hb; omega
    · by_contra hn
      have ha := hp.1.1
      have he : Embeds (Shape.fork 2 1 1).tree p.shape.tree := by
        simpa [ForkCode.shape,hb] using
          (Shape.fork_embedding_sufficient (by omega : 2 ≤ p.h) (by omega : 1 ≤ p.a) (by omega : 1 ≤ p.b))
      exact hf (embeds_trans he hp.2.2.2)
  refine ⟨p,⟨hp.1,by omega⟩,hp.2.1,?_⟩
  simpa [ForkCode.III1Tree,show p.h ≠ 2 by omega] using hp.2.2

end RootedTree

-- Unconditional bound for an already represented suffix.
theorem rowIII1_represented_suffix_bound {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 7 seq) (hrep : ∀ i, ∃ p, (seq i).III1Represents p) :
    3+n ≤ 844424930131960 := by
  classical
  choose p hp using hrep
  let ps := List.ofFn p
  have hfit : ForkCode.Fits 7 ps := by
    apply ForkCode.fits_ofFn
    intro i; rw [(hp i).2.1]; exact hb.1 i
  have hbad : ForkCode.TupleBad ps := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    exact hb.2 i j hij (embeds_trans (hp i).2.2.1
      (embeds_trans (ForkCode.III1_le_embeds (hp i).1 (hp j).1 hle) (hp j).2.2.2))
  have hall : ∀ q ∈ ps, ForkCode.Allowed [0,1,1] (initial [0,1,1] []) q := by
    change ∀ q ∈ List.ofFn p, ForkCode.Allowed [0,1,1] (initial [0,1,1] []) q
    rw [List.forall_mem_ofFn_iff]
    intro i; exact ForkCode.allowed_II1 (p i) (hp i).1.1 (hp i).1.2
  have h := ForkCode.fork_row_bound ps hfit hbad hall
  have hlen : ps.length = n := by simp [ps]
  omega

-- Explicit remaining obligation: arbitrary actual trees must admit
-- the canonical III1 representation. No axiom is added for this.
theorem rowIII1_suffix_bound_of_classification (hc : RootedTree.III1Classification)
    {n : Nat} (seq : Fin n → RootedTree) (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 2 1 1).tree (seq i))
    (hd : ∀ i, ¬ Embeds (Double.tree 1 1 2) (seq i)) :
    3+n ≤ 844424930131960 :=
  rowIII1_represented_suffix_bound seq hb (fun i => hc (seq i) (hs i) (hf i) (hd i))

end WeakTree3
