import Tree3RowII46

/-! V8: the entire S3,Q prefix branch, without assuming the third
term uses its full budget. Enlarging the third tree strengthens its
forbidden-pattern consequence for the suffix, not its original budget.
Candidate Lean proof; no claim of successful compilation. -/
namespace WeakTree3

-- The old third term embeds into the larger pattern, not conversely.
-- Any occurrence of the larger pattern in the suffix would give an
-- occurrence of the old term, contradicting badness by transitivity.
theorem q_suffix_after_expansion {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3≤len) (P : Shape)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree)
    (hf : Embeds (seq ⟨2,by omega⟩) P.tree) :
    ∃ tail : Fin (len-3) → RootedTree, BudgetBad 7 tail ∧
      (∀ i, ¬ Embeds Shape.star3.tree (tail i)) ∧
      (∀ i, ¬ Embeds Shape.q.tree (tail i)) ∧
      (∀ i, ¬ Embeds P.tree (tail i)) := by
  let f : Fin (len-3) → Fin len := fun i => ⟨i.val+3,by have hi := i.isLt; omega⟩
  let tail : Fin (len-3) → RootedTree := seq ∘ f
  refine ⟨tail,?_,?_,?_,?_⟩
  · constructor
    · intro i
      have hi := hb.1 (f i)
      change (seq (f i)).n ≤ i.val + 3 + 4 at hi
      change (seq (f i)).n ≤ 7 + i.val
      omega
    · intro i j hij
      exact hb.2 (f i) (f j) (by change i.val+3 < j.val+3; have hi : i.val<j.val := hij; omega)
  · intro i hi
    exact hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val + 3; omega) (embeds_trans hs hi)
  · intro i hi
    exact hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val + 3; omega) (embeds_trans hq hi)
  · intro i hi
    exact hb.2 ⟨2,by omega⟩ (f i) (by change 2 < i.val + 3; omega) (embeds_trans hf hi)

namespace ForkCode

theorem avoids_path5 {T : RootedTree} {p : ForkCode} (hp : T.Represents p)
    (h : ¬ Embeds (Shape.path 5).tree T) : p.h+p.a<5 := by
  by_contra hn
  have he : Embeds (Shape.path 5).tree p.shape.tree := by
    by_cases h0 : p.b=0
    · have hh := hp.1.2 h0
      simp only [shape,h0,if_true]
      apply Shape.path_into_path
      omega
    · simp only [shape,h0,if_false]
      exact Shape.path_into_fork (by omega)
  exact h (embeds_trans he hp.2.2.2)

-- A finite bounding space of coordinate values; not an enumeration
-- of rooted trees and not an assumption of finite forbidden classes.
def tinySpace : List ForkCode :=
  (List.range 5).flatMap (fun h => (List.range 5).flatMap (fun a =>
    (List.range 5).map (fun b => ⟨h,a,b⟩)))

theorem tinySpace_length : tinySpace.length = 125 := by
  unfold tinySpace
  simp [List.length_flatMap]

theorem tinySpace_mem {p : ForkCode} (h1 : p.h<5) (h2 : p.a<5) (h3 : p.b<5) : p∈tinySpace := by
  unfold tinySpace
  exact List.mem_flatMap.mpr ⟨p.h,List.mem_range.mpr h1,
    List.mem_flatMap.mpr ⟨p.a,List.mem_range.mpr h2,
      List.mem_map.mpr ⟨p.b,List.mem_range.mpr h3,by cases p; rfl⟩⟩⟩

theorem tiny_list_bound (ps : List ForkCode) (hb : TupleBad ps)
    (hg : ∀ p ∈ ps, p.genuine ∧ p.h+p.a<5) : ps.length≤125 := by
  classical
  have hs : ps.toFinset ⊆ tinySpace.toFinset := by
    intro p hp
    simp only [List.mem_toFinset] at hp ⊢
    have h := hg p hp
    have ha := h.1.1
    exact tinySpace_mem (by omega) (by omega) (by omega)
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup (bad_nodup hb)] at hc
  have hlen := List.toFinset_card_le tinySpace
  rw [tinySpace_length] at hlen
  omega

end ForkCode

theorem q_path_suffix_bound {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hq : ∀ i, ¬ Embeds Shape.q.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.path 5).tree (seq i)) : n≤125 := by
  obtain ⟨ps,hl,hfit,hbad,hg⟩ := ForkCode.list_representation seq hb hs hq
    (fun p => p.h+p.a<5) (fun i p hp => ForkCode.avoids_path5 hp (hf i))
  have h := ForkCode.tiny_list_bound ps hbad hg
  omega

-- Every actual third tree following S3,Q can be safely extended
-- to one of seven patterns, without changing the sequence or needing
-- to verify incoming nonembeddings after a replacement.
theorem q_third_expansion {T : RootedTree} (hn : T.n≤6)
    (hs : ¬ Embeds Shape.star3.tree T) (hq : ¬ Embeds Shape.q.tree T) :
    Embeds T (Shape.path 5).tree ∨
    Embeds T (Shape.fork 3 1 1).tree ∨
    Embeds T (Shape.fork 2 2 1).tree ∨
    Embeds T (Shape.fork 1 3 1).tree ∨
    Embeds T (Shape.fork 1 2 2).tree ∨
    Embeds T (Shape.fork 0 4 1).tree ∨
    Embeds T (Shape.fork 0 3 2).tree := by
  obtain ⟨p,hp⟩ := T.forbidden_star_q_representation hs hq
  have hc : p.cost≤6 := by rw [hp.2.1]; exact hn
  have hba := hp.1.1
  by_cases hz : p.b=0
  · left
    have hh := hp.1.2 hz
    have he : Embeds p.shape.tree (Shape.path 5).tree := by
      simp only [ForkCode.shape,hz,if_true]
      unfold ForkCode.cost at hc
      exact Shape.path_into_path (by omega)
    exact embeds_trans hp.2.2.1 he
  · let H := p.h+(6-p.cost)
    have hsum : H+p.a+p.b=5 := by dsimp [H]; unfold ForkCode.cost at *; omega
    have hH : p.h≤H := by dsimp [H]; omega
    have he : Embeds T (Shape.fork H p.a p.b).tree := by
      apply embeds_trans hp.2.2.1
      simp only [ForkCode.shape,hz,if_false]
      exact Shape.fork_embedding_sufficient hH le_rfl le_rfl
    have hc : (H=3 ∧ p.a=1 ∧ p.b=1) ∨ (H=2 ∧ p.a=2 ∧ p.b=1) ∨
      (H=1 ∧ p.a=3 ∧ p.b=1) ∨ (H=1 ∧ p.a=2 ∧ p.b=2) ∨
      (H=0 ∧ p.a=4 ∧ p.b=1) ∨ (H=0 ∧ p.a=3 ∧ p.b=2) := by omega
    right
    rcases hc with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · exact Or.inl (by simpa only [h1,h2,h3] using he)
    · exact Or.inr (Or.inl (by simpa only [h1,h2,h3] using he))
    · exact Or.inr (Or.inr (Or.inl (by simpa only [h1,h2,h3] using he)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [h1,h2,h3] using he))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [h1,h2,h3] using he)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa only [h1,h2,h3] using he)))))

-- Full branch under the first TWO prefix embeddings only. No condition
-- on the third shape (including whether it uses the full budget).
theorem q_prefix_bound {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 2≤len)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree) : len ≤ 844424930131960 := by
  by_cases h3 : 3≤len
  · have hn : (seq ⟨2,by omega⟩).n≤6 := hb.1 ⟨2,by omega⟩
    have hs' : ¬ Embeds Shape.star3.tree (seq ⟨2,by omega⟩) := by
      intro he
      exact hb.2 ⟨0,by omega⟩ ⟨2,by omega⟩ (by change 0 < 2; decide) (embeds_trans hs he)
    have hq' : ¬ Embeds Shape.q.tree (seq ⟨2,by omega⟩) := by
      intro he
      exact hb.2 ⟨1,by omega⟩ ⟨2,by omega⟩ (by change 1 < 2; decide) (embeds_trans hq he)
    rcases q_third_expansion hn hs' hq' with hp|hp|hp|hp|hp|hp|hp
    · obtain ⟨tail,ht,h1,h2,hf⟩ := q_suffix_after_expansion seq hb h3 (.path 5) hs hq hp
      have h := q_path_suffix_bound tail ht h1 h2 hf
      omega
    · obtain ⟨tail,ht,h1,h2,hf⟩ := q_suffix_after_expansion seq hb h3 (.fork 3 1 1) hs hq hp
      have h := rowII1_suffix_bound tail ht h1 h2 hf
      omega
    · obtain ⟨tail,ht,h1,h2,hf⟩ := q_suffix_after_expansion seq hb h3 (.fork 2 2 1) hs hq hp
      obtain ⟨s,v,hr,hv⟩ := rowII2_suffix_run tail ht h1 h2 hf
      have h := row_II_2_bound hr
      omega
    · obtain ⟨tail,ht,h1,h2,hf⟩ := q_suffix_after_expansion seq hb h3 (.fork 1 3 1) hs hq hp
      obtain ⟨s,v,hr,hv⟩ := rowII3_suffix_run tail ht h1 h2 hf
      have h := row_II_3_bound hr
      omega
    · obtain ⟨tail,ht,h1,h2,hf⟩ := q_suffix_after_expansion seq hb h3 (.fork 1 2 2) hs hq hp
      obtain ⟨ps,hl,hfit,hbad,hg⟩ := ForkCode.list_representation tail ht h1 h2 ForkCode.legalII4
        (fun i p hp => ForkCode.legalII4_of_avoids hp (hf i))
      have h := ForkCode.II4_list_bound ps hfit hbad hg
      omega
    · obtain ⟨tail,ht,h1,h2,hf⟩ := q_suffix_after_expansion seq hb h3 (.fork 0 4 1) hs hq hp
      obtain ⟨s,v,hr,hv⟩ := rowII5_suffix_run tail ht h1 h2 hf
      have h := run_bound [] row_II_5_aux 776 row_II_5_aux_closed row_II_5_aux_initial hr
      omega
    · obtain ⟨tail,ht,h1,h2,hf⟩ := q_suffix_after_expansion seq hb h3 (.fork 0 3 2) hs hq hp
      obtain ⟨ps,hl,hfit,hbad,hg⟩ := ForkCode.list_representation tail ht h1 h2 ForkCode.legalII6
        (fun i p hp => ForkCode.legalII6_of_avoids hp (hf i))
      have h := ForkCode.II6_list_bound ps hfit hbad hg
      omega
  · omega

end WeakTree3
