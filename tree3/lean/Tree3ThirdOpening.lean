import Tree3Openings

/-! Third opening after S3 and F(2,1,1). -/
namespace WeakTree3
namespace Openings

inductive ThirdPattern where
  | path | f131 | f122 | f041 | f032 | c112 | c211
  deriving DecidableEq, Fintype, Repr

namespace ThirdPattern

def tree : ThirdPattern → RootedTree
  | .path => (Shape.path 5).tree
  | .f131 => (Shape.fork 1 3 1).tree
  | .f122 => (Shape.fork 1 2 2).tree
  | .f041 => (Shape.fork 0 4 1).tree
  | .f032 => (Shape.fork 0 3 2).tree
  | .c112 => Double.tree 1 1 2
  | .c211 => Double.tree 2 1 1

theorem size (p : ThirdPattern) : p.tree.n = 6 := by
  cases p <;> rfl

theorem avoids (p : ThirdPattern) :
    ¬ Embeds Shape.star3.tree p.tree ∧
    ¬ Embeds (Shape.fork 2 1 1).tree p.tree := by
  have h : ∀ p : ThirdPattern,
      ¬ BEmb Shape.star3.tree p.tree ∧
      ¬ BEmb (Shape.fork 2 1 1).tree p.tree := by
    native_decide
  exact ⟨fun he => (h p).1 ((bemb_iff _ _).mpr he),
    fun he => (h p).2 ((bemb_iff _ _).mpr he)⟩

end ThirdPattern

def ThirdCheck (n : Nat) (hn : 0 < n) : Prop :=
  ∀ p : ParentCode n,
    ¬ BEmb Shape.star3.tree (fromCode n hn p) →
    ¬ BEmb (Shape.fork 2 1 1).tree (fromCode n hn p) →
    ∃ q : ThirdPattern, BEmb (fromCode n hn p) q.tree

-- These finite certificates only concern trees of at most six vertices.
theorem thirdCheck_small (n : Nat) (hn : 0 < n) (h : n ≤ 6) :
    ThirdCheck n hn := by
  interval_cases n <;> unfold ThirdCheck <;> native_decide +revert

theorem third_expansion (T : RootedTree) (hn : T.n ≤ 6)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) :
    ∃ q : ThirdPattern, Embeds T q.tree := by
  have hc := thirdCheck_small T.n T.nonempty hn (codeOf T)
  rw [fromCode_codeOf] at hc
  obtain ⟨q,hq⟩ := hc (fun he => hs ((bemb_iff _ _).mp he))
    (fun he => hf ((bemb_iff _ _).mp he))
  exact ⟨q,(bemb_iff _ _).mp hq⟩

end Openings

theorem normalize_third_after_f211 {len : Nat} {seq : Fin len → RootedTree}
    (hb : BadSequence seq) (hl : 3 ≤ len)
    (hs : seq ⟨0,by omega⟩ = Shape.star3.tree)
    (hf : seq ⟨1,by omega⟩ = (Shape.fork 2 1 1).tree) :
    ∃ p : Openings.ThirdPattern,
      BadSequence (replaceAt seq ⟨2,by omega⟩ p.tree) ∧
      replaceAt seq ⟨2,by omega⟩ p.tree ⟨0,by omega⟩ = Shape.star3.tree ∧
      replaceAt seq ⟨2,by omega⟩ p.tree ⟨1,by omega⟩ = (Shape.fork 2 1 1).tree ∧
      replaceAt seq ⟨2,by omega⟩ p.tree ⟨2,by omega⟩ = p.tree := by
  have hn : (seq ⟨2,by omega⟩).n ≤ 6 := hb.1 ⟨2,by omega⟩
  have hn1 : ¬ Embeds Shape.star3.tree (seq ⟨2,by omega⟩) := by
    intro he
    apply hb.2 ⟨0,by omega⟩ ⟨2,by omega⟩ (by change 0 < 2; omega)
    simpa only [hs] using he
  have hn2 : ¬ Embeds (Shape.fork 2 1 1).tree (seq ⟨2,by omega⟩) := by
    intro he
    apply hb.2 ⟨1,by omega⟩ ⟨2,by omega⟩ (by change 1 < 2; omega)
    simpa only [hf] using he
  obtain ⟨p,hp⟩ := Openings.third_expansion _ hn hn1 hn2
  have hi : ∀ i : Fin len, i < (⟨2,by omega⟩ : Fin len) →
      ¬ Embeds (seq i) p.tree := by
    intro i hi
    have hi' : i.val = 0 ∨ i.val = 1 := by
      change i.val < 2 at hi
      omega
    rcases hi' with h|h
    · have he : i = (⟨0,by omega⟩ : Fin len) := Fin.ext h
      rw [he,hs]
      exact (Openings.ThirdPattern.avoids p).1
    · have he : i = (⟨1,by omega⟩ : Fin len) := Fin.ext h
      rw [he,hf]
      exact (Openings.ThirdPattern.avoids p).2
  have hsize : p.tree.n ≤ (2 : Nat)+4 := by
    rw [Openings.ThirdPattern.size]
  refine ⟨p,bad_replace_at hb ⟨2,by omega⟩ p.tree hsize hp hi,?_,?_,?_⟩
  · rw [replaceAt_other _ _ _ _ (by intro he; have := congrArg Fin.val he; simp at this),hs]
  · rw [replaceAt_other _ _ _ _ (by intro he; have := congrArg Fin.val he; simp at this),hf]
  · exact replaceAt_self _ _ _

end WeakTree3
