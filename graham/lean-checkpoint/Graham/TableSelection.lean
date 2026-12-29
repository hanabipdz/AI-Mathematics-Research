import Graham.Geometry

noncomputable section
namespace Graham

def wordPair {L : ℕ} (a c : Fin L) : Vertex (L+L) :=
  Fin.append (fun i => decide (i=a)) (fun i => decide (i=c))

theorem wordPair_eq {L : ℕ} {a b c d : Fin L}
    (h : wordPair a c = wordPair b d) : a=b ∧ c=d := by
  have h1 := congrFun h (Fin.castAdd L a)
  have h2 := congrFun h (Fin.natAdd L c)
  simp only [wordPair, Fin.append_left] at h1
  simp only [wordPair, Fin.append_right] at h2
  simpa using And.intro h1 h2

theorem wordPair_rectangle {L : ℕ} {a b c d : Fin L}
    (hab : a ≠ b) (hcd : c ≠ d) :
    Rect (wordPair a c) (wordPair b d) (wordPair a d) (wordPair b c) := by
  refine ⟨fun h => hab (wordPair_eq h).1, fun h => hcd (wordPair_eq h).2,
    fun h => hab (wordPair_eq h).1, fun h => hab (wordPair_eq h).1.symm,
    fun h => hcd (wordPair_eq h).2.symm, fun h => hab (wordPair_eq h).1, ?_⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [wordPair]
  · intro j
    simp only [wordPair, Fin.append_right]
    exact add_comm _ _

theorem same_table_rectangle {K : ℕ} (hK : 0 < K)
    (f : Vertex (4*K^2 + 4*K^2) → Fin K) :
    ∃ a b c d, Rect a b c d ∧ f a = f b ∧ f a = f c ∧ f a = f d := by
  obtain ⟨a,b,c,d,hab,hcd,h1,h2,h3⟩ :=
    grid_rectangle hK rfl (fun a c => f (wordPair a c))
  exact ⟨_, _, _, _, wordPair_rectangle hab hcd, h3, h1, h2⟩

end Graham
