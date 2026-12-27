import Tree3RowII23

/-! Additional Q-prefix coarse branch: third term F(0,4,1).
Use seven distinct chain labels, whose costs are at most the actual sizes.
The auxiliary certificate is independent of the original thirteen rows. -/
namespace WeakTree3
namespace ForkCode

def II5Legal (p : ForkCode) : Prop := p.genuine ∧ (0 < p.b → p.a ≤ 3)

def chainLabelII5 (p : ForkCode) : Nat :=
  if p.b=0 then 1 else if p.a=1 then 2 else if p.a=2 then p.b+2 else p.b+4

def encodeII5 (p : ForkCode) : Mixed.Item :=
  .chain p.chainLabelII5 (p.cost-p.chainLabelII5)

theorem II5_legal_of_avoids {T : RootedTree} {p : ForkCode} (hp : T.Represents p)
    (hf : ¬ Embeds (Shape.fork 0 4 1).tree T) : p.II5Legal := by
  refine ⟨hp.1,?_⟩
  intro hb
  have hn := avoids_orthant hp (by decide : 1≤1) hf
  by_contra ha
  exact hn ⟨Nat.zero_le _,by omega,by omega⟩

theorem II5_label_bounds {p : ForkCode} (hp : p.II5Legal) :
    1≤p.chainLabelII5 ∧ p.chainLabelII5≤7 ∧ p.chainLabelII5≤p.cost := by
  have hba := hp.1.1
  unfold chainLabelII5 cost
  split_ifs with hb ha hA
  · omega
  · omega
  · omega
  · have hh := hp.2 (by omega)
    omega

theorem II5_cost {p : ForkCode} (hp : p.II5Legal) : (encodeII5 p).cost=p.cost := by
  have hh := (II5_label_bounds hp).2.2
  simp only [encodeII5,Mixed.Item.cost]
  omega

theorem II5_allowed {p : ForkCode} (hp : p.II5Legal) :
    (encodeII5 p).Allowed [] (initial [] [1,2,3,4,5,6,7]) := by
  have hh := II5_label_bounds hp
  change p.chainLabelII5 ∈ ([1,2,3,4,5,6,7] : List Nat)
  simp only [List.mem_cons,List.mem_singleton]
  omega

-- The labels distinguish paths from the six sorted arm pairs.
theorem II5_label_reflects {p q : ForkCode} (hp : p.II5Legal) (hq : q.II5Legal)
    (he : p.chainLabelII5=q.chainLabelII5) :
    (p.b=0 ∧ q.b=0) ∨ (p.a=q.a ∧ p.b=q.b) := by
  have hpba := hp.1.1
  have hqba := hq.1.1
  by_cases hb : p.b=0 <;> by_cases hB : q.b=0
  · exact Or.inl ⟨hb,hB⟩
  · have hqA := hq.2 (by omega)
    simp only [chainLabelII5,hb,hB,if_true,if_false] at he
    split_ifs at he <;> omega
  · have hpa := hp.2 (by omega)
    simp only [chainLabelII5,hb,hB,if_true,if_false] at he
    split_ifs at he <;> omega
  · have hpa := hp.2 (by omega)
    have hqA := hq.2 (by omega)
    right
    simp only [chainLabelII5,hb,hB,if_false] at he
    split_ifs at he <;> omega

theorem II5_le {p q : ForkCode} (hp : p.II5Legal) (hq : q.II5Legal)
    (he : (encodeII5 p).le (encodeII5 q)) : p.le q := by
  change p.chainLabelII5=q.chainLabelII5 ∧
    p.cost-p.chainLabelII5≤q.cost-q.chainLabelII5 at he
  have hpl := (II5_label_bounds hp).2.2
  have hql := (II5_label_bounds hq).2.2
  have hc : p.cost≤q.cost := by omega
  rcases II5_label_reflects hp hq he.1 with ⟨hb,hB⟩|⟨ha,hb⟩
  · have hh := hp.1.2 hb
    have hH := hq.1.2 hB
    unfold cost at hc
    exact ⟨by omega,by omega,by omega⟩
  · unfold cost at hc
    exact ⟨by omega,by omega,by omega⟩

end ForkCode

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def row_II_5_aux : List Entry := [
  ⟨⟨[], [1, 2, 3, 4, 5, 6, 7]⟩, 7⟩,
  ⟨⟨[], [2, 3, 4, 5, 6, 7]⟩, 14⟩,
  ⟨⟨[], [1, 3, 4, 5, 6, 7]⟩, 13⟩,
  ⟨⟨[], [1, 2, 4, 5, 6, 7]⟩, 12⟩,
  ⟨⟨[], [1, 2, 3, 5, 6, 7]⟩, 11⟩,
  ⟨⟨[], [1, 2, 3, 4, 6, 7]⟩, 10⟩,
  ⟨⟨[], [1, 2, 3, 4, 5, 7]⟩, 9⟩,
  ⟨⟨[], [1, 2, 3, 4, 5, 6]⟩, 8⟩,
  ⟨⟨[], [3, 4, 5, 6, 7]⟩, 27⟩,
  ⟨⟨[], [2, 4, 5, 6, 7]⟩, 26⟩,
  ⟨⟨[], [2, 3, 5, 6, 7]⟩, 25⟩,
  ⟨⟨[], [2, 3, 4, 6, 7]⟩, 24⟩,
  ⟨⟨[], [2, 3, 4, 5, 7]⟩, 23⟩,
  ⟨⟨[], [2, 3, 4, 5, 6]⟩, 22⟩,
  ⟨⟨[], [1, 4, 5, 6, 7]⟩, 24⟩,
  ⟨⟨[], [1, 3, 5, 6, 7]⟩, 23⟩,
  ⟨⟨[], [1, 3, 4, 6, 7]⟩, 22⟩,
  ⟨⟨[], [1, 3, 4, 5, 7]⟩, 21⟩,
  ⟨⟨[], [1, 3, 4, 5, 6]⟩, 20⟩,
  ⟨⟨[], [1, 2, 5, 6, 7]⟩, 21⟩,
  ⟨⟨[], [1, 2, 4, 6, 7]⟩, 20⟩,
  ⟨⟨[], [1, 2, 4, 5, 7]⟩, 19⟩,
  ⟨⟨[], [1, 2, 4, 5, 6]⟩, 18⟩,
  ⟨⟨[], [1, 2, 3, 6, 7]⟩, 18⟩,
  ⟨⟨[], [1, 2, 3, 5, 7]⟩, 17⟩,
  ⟨⟨[], [1, 2, 3, 5, 6]⟩, 16⟩,
  ⟨⟨[], [1, 2, 3, 4, 7]⟩, 15⟩,
  ⟨⟨[], [1, 2, 3, 4, 6]⟩, 14⟩,
  ⟨⟨[], [1, 2, 3, 4, 5]⟩, 12⟩,
  ⟨⟨[], [4, 5, 6, 7]⟩, 52⟩,
  ⟨⟨[], [3, 5, 6, 7]⟩, 51⟩,
  ⟨⟨[], [3, 4, 6, 7]⟩, 50⟩,
  ⟨⟨[], [3, 4, 5, 7]⟩, 49⟩,
  ⟨⟨[], [3, 4, 5, 6]⟩, 48⟩,
  ⟨⟨[], [2, 5, 6, 7]⟩, 49⟩,
  ⟨⟨[], [2, 4, 6, 7]⟩, 48⟩,
  ⟨⟨[], [2, 4, 5, 7]⟩, 47⟩,
  ⟨⟨[], [2, 4, 5, 6]⟩, 46⟩,
  ⟨⟨[], [2, 3, 6, 7]⟩, 46⟩,
  ⟨⟨[], [2, 3, 5, 7]⟩, 45⟩,
  ⟨⟨[], [2, 3, 5, 6]⟩, 44⟩,
  ⟨⟨[], [2, 3, 4, 7]⟩, 43⟩,
  ⟨⟨[], [2, 3, 4, 6]⟩, 42⟩,
  ⟨⟨[], [2, 3, 4, 5]⟩, 40⟩,
  ⟨⟨[], [1, 5, 6, 7]⟩, 45⟩,
  ⟨⟨[], [1, 4, 6, 7]⟩, 44⟩,
  ⟨⟨[], [1, 4, 5, 7]⟩, 43⟩,
  ⟨⟨[], [1, 4, 5, 6]⟩, 42⟩,
  ⟨⟨[], [1, 3, 6, 7]⟩, 42⟩,
  ⟨⟨[], [1, 3, 5, 7]⟩, 41⟩,
  ⟨⟨[], [1, 3, 5, 6]⟩, 40⟩,
  ⟨⟨[], [1, 3, 4, 7]⟩, 39⟩,
  ⟨⟨[], [1, 3, 4, 6]⟩, 38⟩,
  ⟨⟨[], [1, 3, 4, 5]⟩, 36⟩,
  ⟨⟨[], [1, 2, 6, 7]⟩, 38⟩,
  ⟨⟨[], [1, 2, 5, 7]⟩, 37⟩,
  ⟨⟨[], [1, 2, 5, 6]⟩, 36⟩,
  ⟨⟨[], [1, 2, 4, 7]⟩, 35⟩,
  ⟨⟨[], [1, 2, 4, 6]⟩, 34⟩,
  ⟨⟨[], [1, 2, 4, 5]⟩, 32⟩,
  ⟨⟨[], [1, 2, 3, 7]⟩, 31⟩,
  ⟨⟨[], [1, 2, 3, 6]⟩, 30⟩,
  ⟨⟨[], [1, 2, 3, 5]⟩, 28⟩,
  ⟨⟨[], [1, 2, 3, 4]⟩, 24⟩,
  ⟨⟨[], [5, 6, 7]⟩, 101⟩,
  ⟨⟨[], [4, 6, 7]⟩, 100⟩,
  ⟨⟨[], [4, 5, 7]⟩, 99⟩,
  ⟨⟨[], [4, 5, 6]⟩, 98⟩,
  ⟨⟨[], [3, 6, 7]⟩, 98⟩,
  ⟨⟨[], [3, 5, 7]⟩, 97⟩,
  ⟨⟨[], [3, 5, 6]⟩, 96⟩,
  ⟨⟨[], [3, 4, 7]⟩, 95⟩,
  ⟨⟨[], [3, 4, 6]⟩, 94⟩,
  ⟨⟨[], [3, 4, 5]⟩, 92⟩,
  ⟨⟨[], [2, 6, 7]⟩, 94⟩,
  ⟨⟨[], [2, 5, 7]⟩, 93⟩,
  ⟨⟨[], [2, 5, 6]⟩, 92⟩,
  ⟨⟨[], [2, 4, 7]⟩, 91⟩,
  ⟨⟨[], [2, 4, 6]⟩, 90⟩,
  ⟨⟨[], [2, 4, 5]⟩, 88⟩,
  ⟨⟨[], [2, 3, 7]⟩, 87⟩,
  ⟨⟨[], [2, 3, 6]⟩, 86⟩,
  ⟨⟨[], [2, 3, 5]⟩, 84⟩,
  ⟨⟨[], [2, 3, 4]⟩, 80⟩,
  ⟨⟨[], [1, 6, 7]⟩, 86⟩,
  ⟨⟨[], [1, 5, 7]⟩, 85⟩,
  ⟨⟨[], [1, 5, 6]⟩, 84⟩,
  ⟨⟨[], [1, 4, 7]⟩, 83⟩,
  ⟨⟨[], [1, 4, 6]⟩, 82⟩,
  ⟨⟨[], [1, 4, 5]⟩, 80⟩,
  ⟨⟨[], [1, 3, 7]⟩, 79⟩,
  ⟨⟨[], [1, 3, 6]⟩, 78⟩,
  ⟨⟨[], [1, 3, 5]⟩, 76⟩,
  ⟨⟨[], [1, 3, 4]⟩, 72⟩,
  ⟨⟨[], [1, 2, 7]⟩, 71⟩,
  ⟨⟨[], [1, 2, 6]⟩, 70⟩,
  ⟨⟨[], [1, 2, 5]⟩, 68⟩,
  ⟨⟨[], [1, 2, 4]⟩, 64⟩,
  ⟨⟨[], [1, 2, 3]⟩, 56⟩,
  ⟨⟨[], [6, 7]⟩, 198⟩,
  ⟨⟨[], [5, 7]⟩, 197⟩,
  ⟨⟨[], [5, 6]⟩, 196⟩,
  ⟨⟨[], [4, 7]⟩, 195⟩,
  ⟨⟨[], [4, 6]⟩, 194⟩,
  ⟨⟨[], [4, 5]⟩, 192⟩,
  ⟨⟨[], [3, 7]⟩, 191⟩,
  ⟨⟨[], [3, 6]⟩, 190⟩,
  ⟨⟨[], [3, 5]⟩, 188⟩,
  ⟨⟨[], [3, 4]⟩, 184⟩,
  ⟨⟨[], [2, 7]⟩, 183⟩,
  ⟨⟨[], [2, 6]⟩, 182⟩,
  ⟨⟨[], [2, 5]⟩, 180⟩,
  ⟨⟨[], [2, 4]⟩, 176⟩,
  ⟨⟨[], [2, 3]⟩, 168⟩,
  ⟨⟨[], [1, 7]⟩, 167⟩,
  ⟨⟨[], [1, 6]⟩, 166⟩,
  ⟨⟨[], [1, 5]⟩, 164⟩,
  ⟨⟨[], [1, 4]⟩, 160⟩,
  ⟨⟨[], [1, 3]⟩, 152⟩,
  ⟨⟨[], [1, 2]⟩, 136⟩,
  ⟨⟨[], [7]⟩, 391⟩,
  ⟨⟨[], [6]⟩, 390⟩,
  ⟨⟨[], [5]⟩, 388⟩,
  ⟨⟨[], [4]⟩, 384⟩,
  ⟨⟨[], [3]⟩, 376⟩,
  ⟨⟨[], [2]⟩, 360⟩,
  ⟨⟨[], [1]⟩, 328⟩,
  ⟨⟨[], []⟩, 776⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_II_5_aux_closed : closed [] row_II_5_aux 776=true := by native_decide

theorem row_II_5_aux_initial : covers row_II_5_aux (initial [] [1,2,3,4,5,6,7]) 7=true := by native_decide

theorem rowII5_suffix_run {n : Nat} (seq : Fin n → RootedTree) (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hq : ∀ i, ¬ Embeds Shape.q.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 4 1).tree (seq i)) :
    ∃ s v, Run [] (initial [] [1,2,3,4,5,6,7]) 7 s v ∧ 7+n≤v := by
  apply fork_encoding_run seq hb [] [1,2,3,4,5,6,7] ForkCode.II5Legal ForkCode.encodeII5
  · intro i
    obtain ⟨p,hp⟩ := (seq i).forbidden_star_q_representation (hs i) (hq i)
    exact ⟨p,hp,ForkCode.II5_legal_of_avoids hp (hf i)⟩
  · intro p hp; exact le_of_eq (ForkCode.II5_cost hp)
  · intro p hp; exact ForkCode.II5_allowed hp
  · intro p q hp hq he; exact ForkCode.II5_le hp hq he

theorem rowII5_prefix_bound {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3≤len)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree)
    (hf : Embeds (seq ⟨2,by omega⟩) (Shape.fork 0 4 1).tree) : len ≤ 772 := by
  obtain ⟨tail,ht,h1,h2,h3⟩ := q_prefix_suffix seq hb hlen (.fork 0 4 1) hs hq hf
  obtain ⟨s,v,hr,hv⟩ := rowII5_suffix_run tail ht h1 h2 h3
  have h := run_bound [] row_II_5_aux 776 row_II_5_aux_closed row_II_5_aux_initial hr
  omega

end WeakTree3
