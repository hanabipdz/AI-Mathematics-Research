import GrahamR.BracketCovers

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The profile between two distinct columns of a normalized physical row. -/
theorem cross_profile_good {l b n : ℕ} (E : TailEmbedding (l+b) n)
    (w : Vertex l) (u v : Vertex b) (huv : u ≠ v)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ)
    (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) (g : ℕ)
    (hi : ∀ (s : Bool) (a c : Tail), a ≠ c →
      χ (E.point (joinWords w (if s then v else u)) a)
        (E.point (joinWords w (if s then v else u)) c) = baseColor g (diff a c)) :
    GoodProfile g (extractedProfile χ (E.layer (joinWords w u) (joinWords w v))) := by
  have hne : joinWords w u ≠ joinWords w v := fun h => huv (joinWords_inj h).2
  exact E.layer_good_of_tables χ hc hn hst hne (hi false) (hi true)

/-- A finite bracket cover bounds the number of active physical rows. -/
theorem single_physical_cover_bound {X : Type*} [Fintype X] {l b n t : ℕ}
    (E : TailEmbedding (l+b) n) (r : X → Vertex l) (hr : Function.Injective r)
    (u : Fin t → Vertex b) (hu : Function.Injective u)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hst : E.Stable χ) (B : BaseData) (m : Bool → ℕ)
    (hb : ∀ e, LocalBound B e (m e)) (ht : m false + m true < t)
    (hi : ∀ x i (a c : Tail), a ≠ c →
      χ (E.point (joinWords (r x) (u i)) a) (E.point (joinWords (r x) (u i)) c) =
        baseColor B.g (diff a c))
    (C : BracketCover B.g B.compareMask) (hm : B.compareMask < 2^27) :
    Fintype.card X ≤ C.codes.card ^ (t.choose 2) := by
  classical
  let G (x : X) (i j : Fin t) := extractedProfile χ
    (E.layer (joinWords (r x) (u i)) (joinWords (r x) (u j)))
  have hg (x : X) (i j : Fin t) (hij : i < j) : GoodProfile B.g (G x i j) :=
    cross_profile_good E (r x) (u i) (u j) (hu.ne (ne_of_lt hij)) χ hc hn hst B.g
      (fun s a c hac => by cases s <;> exact hi x _ a c hac)
  let br (x : X) (i j : Fin t) (hij : i < j) := C.pick (G x i j) (hg x i j hij)
  let lab (x : X) (ij : PairIndex t) := C.label (G x ij.val.1 ij.val.2)
    (hg x ij.val.1 ij.val.2 ij.property)
  apply single_row_label_bound E r hr u hu χ hc hn hst B m hb ht hi br lab _ hm
  intro x y i j hij he
  exact C.label_sound (hg x i j hij) (hg y i j hij) he

/-- A joint cover gives a bound for two physical row systems with opposite
    central colours and a relation on the cross-column profiles. -/
theorem joint_physical_cover_bound {X : Type*} [Fintype X]
    {l b n l' b' n' t : ℕ}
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
    {rel : Profile → Profile → Prop}
    (C : JointBracketCover A.g B.g A.compareMask B.compareMask rel)
    (hrel : ∀ x i j, i < j → rel
      (extractedProfile χ (E.layer (joinWords (r x) (u i)) (joinWords (r x) (u j))))
      (extractedProfile χ' (E'.layer (joinWords (r' x) (u' i)) (joinWords (r' x) (u' j)))))
    (hm : A.compareMask < 2^27) (hm' : B.compareMask < 2^27) :
    Fintype.card X ≤ C.codes.card ^ (t.choose 2) := by
  classical
  let G (x : X) (i j : Fin t) := extractedProfile χ
    (E.layer (joinWords (r x) (u i)) (joinWords (r x) (u j)))
  let G' (x : X) (i j : Fin t) := extractedProfile χ'
    (E'.layer (joinWords (r' x) (u' i)) (joinWords (r' x) (u' j)))
  have hg (x : X) (i j : Fin t) (hij : i < j) : GoodProfile A.g (G x i j) :=
    cross_profile_good E (r x) (u i) (u j) (hu.ne (ne_of_lt hij)) χ hc hn hst A.g
      (fun s a c hac => by cases s <;> exact hi x _ a c hac)
  have hg' (x : X) (i j : Fin t) (hij : i < j) : GoodProfile B.g (G' x i j) :=
    cross_profile_good E' (r' x) (u' i) (u' j) (hu'.ne (ne_of_lt hij)) χ' hc' hn' hst' B.g
      (fun s a c hac => by cases s <;> exact hi' x _ a c hac)
  let rel' (x : X) (i j : Fin t) (hij : i < j) : rel (G x i j) (G' x i j) :=
    hrel x i j hij
  let picks (x : X) (i j : Fin t) (hij : i < j) :=
    C.picks (G x i j) (G' x i j) (hg x i j hij) (hg' x i j hij) (rel' x i j hij)
  let br (x : X) (i j : Fin t) (hij : i < j) : ProfileBracket A.g (G x i j) :=
    (picks x i j hij).1
  let br' (x : X) (i j : Fin t) (hij : i < j) : ProfileBracket B.g (G' x i j) :=
    (picks x i j hij).2
  let lab (x : X) (ij : PairIndex t) := C.label (G x ij.val.1 ij.val.2)
    (G' x ij.val.1 ij.val.2) (hg x ij.val.1 ij.val.2 ij.property)
    (hg' x ij.val.1 ij.val.2 ij.property) (rel' x ij.val.1 ij.val.2 ij.property)
  apply joint_row_label_bound lab
  apply joint_row_label_injective E E' r r' hr hr' u u' hu hu' χ χ' hc hn hst hc' hn' hst'
    A B ma mb ha hb ht hi hi' hf br br' lab _ hm hm'
  intro x y i j hij he
  exact C.label_sound (hg x i j hij) (hg' x i j hij) (rel' x i j hij)
    (hg y i j hij) (hg' y i j hij) (rel' y i j hij) he

end GrahamR
