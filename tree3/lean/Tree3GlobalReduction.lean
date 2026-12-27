import Tree3Openings

/-! The global upper bound reduces to eight normalized opening cases.
The S3,Q case is discharged by the V8 theorem. The remaining eight
bounds are explicit parameters of the reduction below. -/
namespace WeakTree3

def TargetBound : Nat := 844424930131960

def FirstBound (P : Shape) : Prop :=
  ∀ (len : Nat) (seq : Fin len → RootedTree) (hb : BadSequence seq)
    (hl : 0 < len), seq ⟨0,hl⟩ = P.tree → len ≤ TargetBound

def StarPairBound (P : Shape) : Prop :=
  ∀ (len : Nat) (seq : Fin len → RootedTree) (hb : BadSequence seq)
    (hl : 2 ≤ len), seq ⟨0,by omega⟩ = Shape.star3.tree →
    seq ⟨1,by omega⟩ = P.tree → len ≤ TargetBound

theorem starPairBound_q : StarPairBound .q := by
  intro len seq hb hl h0 h1
  have hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree := by
    rw [h0]
    exact embeds_refl _
  have hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree := by
    rw [h1]
    exact embeds_refl _
  exact q_prefix_bound seq hb hl hs hq

theorem star_first_of_pairs
    (hp : StarPairBound (.path 4))
    (h211 : StarPairBound (.fork 2 1 1))
    (h121 : StarPairBound (.fork 1 2 1))
    (h031 : StarPairBound (.fork 0 3 1))
    (h022 : StarPairBound (.fork 0 2 2)) :
    FirstBound .star3 := by
  intro len seq hb hl h0
  by_cases h2 : 2 ≤ len
  · obtain ⟨P,hP,hb',h0',h1'⟩ := normalize_second_after_star hb h2 h0
    rcases hP with h|h|h|h|h|h <;> subst P
    · exact hp len _ hb' h2 h0' h1'
    · exact h211 len _ hb' h2 h0' h1'
    · exact h121 len _ hb' h2 h0' h1'
    · exact h031 len _ hb' h2 h0' h1'
    · exact h022 len _ hb' h2 h0' h1'
    · exact starPairBound_q len _ hb' h2 h0' h1'
  · unfold TargetBound
    omega

theorem bound_of_opening_bounds
    (hp : FirstBound (.path 3))
    (h111 : FirstBound (.fork 1 1 1))
    (h021 : FirstBound (.fork 0 2 1))
    (hs : FirstBound .star3) :
    ∀ len, HasBadSequence len → len ≤ TargetBound := by
  intro len h
  obtain ⟨seq,hb⟩ := h
  by_cases hl : 0 < len
  · let k : Fin len := ⟨0,hl⟩
    have hn : (seq k).n ≤ 4 := hb.1 k
    have lift (P : Shape) (hP : P.size ≤ 4)
        (he : Embeds (seq k) P.tree) (hbound : FirstBound P) :
        len ≤ TargetBound := by
      have hb' := bad_replace_first hb hl P.tree hP he
      apply hbound len _ hb' hl
      simp [replaceFirst]
    rcases Openings.first_expansion (seq k) hn with h|h|h|h
    · exact lift _ (by decide) h hp
    · exact lift _ (by decide) h h111
    · exact lift _ (by decide) h h021
    · exact lift _ (by decide) h hs
  · unfold TargetBound
    omega

theorem upper_of_remaining_openings
    (hp : FirstBound (.path 3))
    (h111 : FirstBound (.fork 1 1 1))
    (h021 : FirstBound (.fork 0 2 1))
    (hp5 : StarPairBound (.path 4))
    (h211 : StarPairBound (.fork 2 1 1))
    (h121 : StarPairBound (.fork 1 2 1))
    (h031 : StarPairBound (.fork 0 3 1))
    (h022 : StarPairBound (.fork 0 2 2)) :
    ∀ len, HasBadSequence len → len ≤ 844424930131960 :=
  bound_of_opening_bounds hp h111 h021
    (star_first_of_pairs hp5 h211 h121 h031 h022)

theorem exact_of_remaining_openings
    (hp : FirstBound (.path 3))
    (h111 : FirstBound (.fork 1 1 1))
    (h021 : FirstBound (.fork 0 2 1))
    (hp5 : StarPairBound (.path 4))
    (h211 : StarPairBound (.fork 2 1 1))
    (h121 : StarPairBound (.fork 1 2 1))
    (h031 : StarPairBound (.fork 0 3 1))
    (h022 : StarPairBound (.fork 0 2 2)) :
    ClaimedValue 844424930131960 :=
  ⟨weakTree3_lower, upper_of_remaining_openings hp h111 h021 hp5 h211 h121 h031 h022⟩

end WeakTree3
