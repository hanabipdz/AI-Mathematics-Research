import Graham.Basic
import Graham.CompactSelection

noncomputable section
namespace Graham

variable {U : Type*} [Fintype U]

def tableEncoding (F : U → Vertex n → U → Vertex n → Bool) (w : Vertex n) :
    Fin (2 ^ ((Fintype.card U).choose 2)) :=
  let e := Fintype.equivFin U
  let c : Fintype.card (PairIndex (Fintype.card U) → Bool) =
      2 ^ ((Fintype.card U).choose 2) := by
    simp [Fintype.card_fun, pairIndex_card]
  (Fintype.equivFinOfCardEq c) (fun ij => F (e.symm ij.val.1) w (e.symm ij.val.2) w)

def BlockTablesAgree (F : U → Vertex n → U → Vertex n → Bool) (u v : Vertex n) : Prop :=
  ∀ i j, F i u j u = F i v j v

theorem tableEncoding_sound {F : U → Vertex n → U → Vertex n → Bool}
    (hs : ∀ i u j v, F i u j v = F j v i u)
    (hd : ∀ i u, F i u i u = false) {u v : Vertex n}
    (he : tableEncoding F u = tableEncoding F v) : BlockTablesAgree F u v := by
  classical
  unfold tableEncoding at he
  dsimp only at he
  have hh := (Fintype.equivFinOfCardEq
    (show Fintype.card (PairIndex (Fintype.card U) → Bool) =
      2 ^ ((Fintype.card U).choose 2) by simp [Fintype.card_fun, pairIndex_card])).injective he
  have hlt (i j : U) (h : Fintype.equivFin U i < Fintype.equivFin U j) :
      F i u j u = F i v j v := by
    have h' := congrFun hh (⟨(Fintype.equivFin U i, Fintype.equivFin U j), h⟩ :
      PairIndex (Fintype.card U))
    simpa using h'
  intro i j
  rcases lt_trichotomy (Fintype.equivFin U i) (Fintype.equivFin U j) with h|h|h
  · exact hlt i j h
  · have : i = j := (Fintype.equivFin U).injective h
    subst j
    rw [hd, hd]
  · exact (hs i u j u).trans ((hlt j i h).trans (hs j v i v))

theorem select_table_pair {F : U → Vertex n → U → Vertex n → Bool}
    (hs : ∀ i u j v, F i u j v = F j v i u)
    (hd : ∀ i u, F i u i u = false)
    (hn : (Fintype.card U).choose 2 < n) :
    ∃ u v, u ≠ v ∧ BlockTablesAgree F u v := by
  obtain ⟨u,v,huv,he⟩ := equal_table_pair hn (tableEncoding F)
  exact ⟨u,v,huv,tableEncoding_sound hs hd he⟩

theorem select_table_rectangle {F : U → Vertex n → U → Vertex n → Bool}
    (hs : ∀ i u j v, F i u j v = F j v i u)
    (hd : ∀ i u, F i u i u = false)
    (hn : 4 * ((Fintype.card U).choose 2) + 4 ≤ n) :
    ∃ a b c d, Rect a b c d ∧ BlockTablesAgree F a b ∧ BlockTablesAgree F a c ∧ BlockTablesAgree F a d := by
  obtain ⟨a,b,c,d,hr,hab,hac,had⟩ := compact_table_rectangle_le hn (tableEncoding F)
  exact ⟨a,b,c,d,hr,tableEncoding_sound hs hd hab,
    tableEncoding_sound hs hd hac,tableEncoding_sound hs hd had⟩

theorem select_table_four {F : U → Vertex n → U → Vertex n → Bool}
    (hs : ∀ i u j v, F i u j v = F j v i u)
    (hd : ∀ i u, F i u i u = false)
    (hn : 4 * ((Fintype.card U).choose 2) + 4 ≤ n) :
    ∃ w : Fin 4 → Vertex n, Function.Injective w ∧
      Rect (w 0) (w 1) (w 2) (w 3) ∧
      ∀ a b, BlockTablesAgree F (w a) (w b) := by
  classical
  obtain ⟨a,b,c,d,hr,hab,hac,had⟩ := select_table_rectangle hs hd hn
  let w : Fin 4 → Vertex n := ![a,b,c,d]
  have hi : Function.Injective w := by
    intro i j he
    have h1 := hr.1
    have h2 := hr.2.1
    have h3 := hr.2.2.1
    have h4 := hr.2.2.2.1
    have h5 := hr.2.2.2.2.1
    have h6 := hr.2.2.2.2.2.1
    fin_cases i <;> fin_cases j <;> simp [w] at he ⊢ <;> aesop
  have hw : ∀ i, BlockTablesAgree F (w 0) (w i) := by
    intro i
    fin_cases i
    · intro x y; rfl
    · exact hab
    · exact hac
    · exact had
  refine ⟨w, hi, hr, ?_⟩
  intro i j x y
  exact ((hw i x y).symm).trans (hw j x y)

end Graham
