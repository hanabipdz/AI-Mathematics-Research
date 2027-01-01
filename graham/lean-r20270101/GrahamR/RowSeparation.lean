import GrahamR.BracketPhysical
import GrahamR.RestrictedCapacity

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Distinct physical rows have distinct lists of compressed pair labels.
    The chosen columns are fixed and the rows may have arbitrary indices. -/
theorem single_row_label_injective {X : Type*} {l b n t d : ℕ}
    (E : TailEmbedding (l+b) n) (r : X → Vertex l) (hr : Function.Injective r)
    (u : Fin t → Vertex b) (hu : Function.Injective u)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hst : E.Stable χ) (B : BaseData) (m : Bool → ℕ)
    (hb : ∀ e, LocalBound B e (m e)) (ht : m false + m true < t)
    (hi : ∀ x i (a c : Tail), a ≠ c →
      χ (E.point (joinWords (r x) (u i)) a) (E.point (joinWords (r x) (u i)) c) =
        baseColor B.g (diff a c))
    (br : (x : X) → (i j : Fin t) → i < j → ProfileBracket B.g
      (extractedProfile χ (E.layer (joinWords (r x) (u i)) (joinWords (r x) (u j)))))
    (label : X → PairIndex t → Fin d)
    (hl : ∀ x y i j (hij : i < j), label x ⟨(i,j),hij⟩ = label y ⟨(i,j),hij⟩ →
      (br x i j hij).code B.compareMask = (br y i j hij).code B.compareMask)
    (hm : B.compareMask < 2^27) : Function.Injective label := by
  intro x y hxy
  by_contra hne
  let H : Fin t → Profile := fun i =>
    extractedProfile χ (E.layer (joinWords (r x) (u i)) (joinWords (r y) (u i)))
  let br' (s : Bool) (i j : Fin t) (hij : i < j) : ProfileBracket B.g
      (extractedProfile χ (E.layer (joinWords (if s then r y else r x) (u i))
        (joinWords (if s then r y else r x) (u j)))) := by
    cases s
    · exact br x i j hij
    · exact br y i j hij
  have he : ∀ i j (hij : i < j), (br' false i j hij).code B.compareMask =
      (br' true i j hij).code B.compareMask := by
    intro i j hij
    exact hl x y i j hij (congrFun hxy _)
  obtain ⟨hg,hp⟩ := physical_pairs_of_brackets E (hr.ne hne) u hu χ hc hn hst B
    (fun i s a c hac => by cases s <;> exact hi _ i a c hac) br' he hm
  have hh : t ≤ m false + m true := compatible_capacity_same_colour hb H hg hp
  omega

theorem single_row_label_bound {X : Type*} [Fintype X] {l b n t d : ℕ}
    (E : TailEmbedding (l+b) n) (r : X → Vertex l) (hr : Function.Injective r)
    (u : Fin t → Vertex b) (hu : Function.Injective u)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hst : E.Stable χ) (B : BaseData) (m : Bool → ℕ)
    (hb : ∀ e, LocalBound B e (m e)) (ht : m false + m true < t)
    (hi : ∀ x i (a c : Tail), a ≠ c →
      χ (E.point (joinWords (r x) (u i)) a) (E.point (joinWords (r x) (u i)) c) =
        baseColor B.g (diff a c))
    (br : (x : X) → (i j : Fin t) → i < j → ProfileBracket B.g
      (extractedProfile χ (E.layer (joinWords (r x) (u i)) (joinWords (r x) (u j)))))
    (label : X → PairIndex t → Fin d)
    (hl : ∀ x y i j (hij : i < j), label x ⟨(i,j),hij⟩ = label y ⟨(i,j),hij⟩ →
      (br x i j hij).code B.compareMask = (br y i j hij).code B.compareMask)
    (hm : B.compareMask < 2^27) : Fintype.card X ≤ d ^ (t.choose 2) := by
  have hh := Fintype.card_le_of_injective label
    (single_row_label_injective E r hr u hu χ hc hn hst B m hb ht hi br label hl hm)
  simpa only [Fintype.card_fun, Fintype.card_fin, pairIndex_card] using hh

/-- Jointly encoded rows are separated by the two opposite-colour
    capacities, even when cross-colour pairs have no common witness. -/
theorem joint_row_label_injective {X : Type*} {l b n l' b' n' t d : ℕ}
    (E : TailEmbedding (l+b) n) (E' : TailEmbedding (l'+b') n')
    (r : X → Vertex l) (r' : X → Vertex l')
    (hr : Function.Injective r) (hr' : Function.Injective r')
    (u : Fin t → Vertex b) (u' : Fin t → Vertex b')
    (hu : Function.Injective u) (hu' : Function.Injective u')
    (χ : Vertex n → Vertex n → Bool) (χ' : Vertex n' → Vertex n' → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ)
    (hc' : SymColor χ') (hn' : ¬ HasMonoRect χ') (hst' : E'.Stable χ')
    (A B : BaseData) (ma mb : ℕ) (ha : LocalBound A true ma)
    (hb : LocalBound B true mb) (ht : ma + mb < t)
    (hi : ∀ x i (a c : Tail), a ≠ c →
      χ (E.point (joinWords (r x) (u i)) a) (E.point (joinWords (r x) (u i)) c) =
        baseColor A.g (diff a c))
    (hi' : ∀ x i (a c : Tail), a ≠ c →
      χ' (E'.point (joinWords (r' x) (u' i)) a) (E'.point (joinWords (r' x) (u' i)) c) =
        baseColor B.g (diff a c))
    (hf : ∀ x y, x ≠ y → ∀ i,
      extractedProfile χ (E.layer (joinWords (r x) (u i)) (joinWords (r y) (u i))) 26 =
        !(extractedProfile χ' (E'.layer (joinWords (r' x) (u' i))
          (joinWords (r' y) (u' i))) 26))
    (br : (x : X) → (i j : Fin t) → i < j → ProfileBracket A.g
      (extractedProfile χ (E.layer (joinWords (r x) (u i)) (joinWords (r x) (u j)))))
    (br' : (x : X) → (i j : Fin t) → i < j → ProfileBracket B.g
      (extractedProfile χ' (E'.layer (joinWords (r' x) (u' i)) (joinWords (r' x) (u' j)))))
    (label : X → PairIndex t → Fin d)
    (hl : ∀ x y i j (hij : i < j), label x ⟨(i,j),hij⟩ = label y ⟨(i,j),hij⟩ →
      (∀ k : Fin 27, A.compareMask.testBit k.val = true →
        (br x i j hij).select true k = (br y i j hij).select true k) ∧
      (∀ k : Fin 27, B.compareMask.testBit k.val = true →
        (br' x i j hij).select true k = (br' y i j hij).select true k))
    (hm : A.compareMask < 2^27) (hm' : B.compareMask < 2^27) :
    Function.Injective label := by
  intro x y hxy
  by_contra hne
  let H : Fin t → Profile := fun i =>
    extractedProfile χ (E.layer (joinWords (r x) (u i)) (joinWords (r y) (u i)))
  let K : Fin t → Profile := fun i =>
    extractedProfile χ' (E'.layer (joinWords (r' x) (u' i)) (joinWords (r' y) (u' i)))
  let p (s : Bool) (i j : Fin t) (hij : i < j) : ProfileBracket A.g
      (extractedProfile χ (E.layer (joinWords (if s then r y else r x) (u i))
        (joinWords (if s then r y else r x) (u j)))) := by
    cases s
    · exact br x i j hij
    · exact br y i j hij
  let q (s : Bool) (i j : Fin t) (hij : i < j) : ProfileBracket B.g
      (extractedProfile χ' (E'.layer (joinWords (if s then r' y else r' x) (u' i))
        (joinWords (if s then r' y else r' x) (u' j)))) := by
    cases s
    · exact br' x i j hij
    · exact br' y i j hij
  have hp : ∀ i j (hij : i < j) (k : Fin 27), A.compareMask.testBit k.val = true →
      (p false i j hij).select true k = (p true i j hij).select true k := by
    intro i j hij k hk
    exact (hl x y i j hij (congrFun hxy _)).1 k hk
  have hq : ∀ i j (hij : i < j) (k : Fin 27), B.compareMask.testBit k.val = true →
      (q false i j hij).select true k = (q true i j hij).select true k := by
    intro i j hij k hk
    exact (hl x y i j hij (congrFun hxy _)).2 k hk
  obtain ⟨hg,hp'⟩ := physical_colour_pairs_of_selections E (hr.ne hne) u hu χ hc hn hst A true
    (fun i s a c hac => by cases s <;> exact hi _ i a c hac) p hp hm
  obtain ⟨hk,hq'⟩ := physical_colour_pairs_of_selections E' (hr'.ne hne) u' hu' χ' hc' hn' hst' B true
    (fun i s a c hac => by cases s <;> exact hi' _ i a c hac) q hq hm'
  have hh := joint_capacity_same_colour ha hb H K hg hk (hf x y hne) hp' hq' 
  omega

theorem joint_row_label_bound {X : Type*} [Fintype X] {t d : ℕ}
    (label : X → PairIndex t → Fin d) (hinj : Function.Injective label) :
    Fintype.card X ≤ d ^ (t.choose 2) := by
  have hh := Fintype.card_le_of_injective label hinj
  simpa only [Fintype.card_fun, Fintype.card_fin, pairIndex_card] using hh

end GrahamR
