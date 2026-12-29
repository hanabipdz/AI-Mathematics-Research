import Graham.TableSelection

noncomputable section
namespace Graham

def joinWords {m n : ℕ} (u : Vertex m) (v : Vertex n) : Vertex (m+n) :=
  Fin.append u v

theorem joinWords_inj {m n : ℕ} {u u' : Vertex m} {v v' : Vertex n}
    (h : joinWords u v = joinWords u' v') : u = u' ∧ v = v' := by
  constructor
  · funext i
    simpa [joinWords] using congrFun h (Fin.castAdd n i)
  · funext i
    simpa only [joinWords, Fin.append_right] using congrFun h (Fin.natAdd m i)

theorem joinWords_rect {m n : ℕ} {u u' : Vertex m} {v v' : Vertex n}
    (hu : u ≠ u') (hv : v ≠ v') :
    Rect (joinWords u v) (joinWords u' v') (joinWords u v') (joinWords u' v) := by
  refine ⟨fun h => hu (joinWords_inj h).1,
    fun h => hv (joinWords_inj h).2,
    fun h => hu (joinWords_inj h).1,
    fun h => hu (joinWords_inj h).1.symm,
    fun h => hv (joinWords_inj h).2.symm,
    fun h => hu (joinWords_inj h).1, ?_⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [joinWords, Fin.append_left]
  · intro j
    simp only [joinWords, Fin.append_right]
    exact add_comm _ _

theorem compact_table_rectangle (B : ℕ)
    (f : Vertex ((2*B+2)+(2*B+2)) → Fin (2^B)) :
    ∃ a b c d, Rect a b c d ∧ f a = f b ∧ f a = f c ∧ f a = f d := by
  classical
  have hc : Fintype.card (Vertex (2*B+2)) = 4*(2^B)^2 := by
    simp only [Vertex, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [pow_add, pow_mul]
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, Nat.mul_comm 2 B]
    rw [pow_mul]; ring
  let e : Fin (4*(2^B)^2) ≃ Vertex (2*B+2) :=
    Fintype.equivOfCardEq (by simp [hc])
  obtain ⟨a,b,c,d,hab,hcd,h1,h2,h3⟩ :=
    grid_rectangle (by positivity : 0 < 2^B) rfl
      (fun i j => f (joinWords (e i) (e j)))
  exact ⟨_, _, _, _, joinWords_rect (e.injective.ne hab) (e.injective.ne hcd),
    h3, h1, h2⟩

def padWord {m n : ℕ} (_h : m ≤ n) (u : Vertex m) : Vertex n :=
  fun i => if hi : i.val < m then u ⟨i.val,hi⟩ else false

theorem padWord_inj {m n : ℕ} (h : m ≤ n) : Function.Injective (padWord h) := by
  intro u v he
  funext i
  have hh := congrFun he (Fin.castLE h i)
  simpa [padWord, i.isLt] using hh

theorem padWord_rect {m n : ℕ} (h : m ≤ n) {a b c d : Vertex m}
    (hr : Rect a b c d) : Rect (padWord h a) (padWord h b)
      (padWord h c) (padWord h d) := by
  refine ⟨(padWord_inj h).ne hr.1, (padWord_inj h).ne hr.2.1,
    (padWord_inj h).ne hr.2.2.1, (padWord_inj h).ne hr.2.2.2.1,
    (padWord_inj h).ne hr.2.2.2.2.1, (padWord_inj h).ne hr.2.2.2.2.2.1, ?_⟩
  intro i
  by_cases hi : i.val < m
  · simpa [padWord, hi] using hr.2.2.2.2.2.2 (⟨i.val,hi⟩ : Fin m)
  · simp [padWord, hi]

theorem compact_table_rectangle_le {B n : ℕ} (hn : 4*B+4 ≤ n)
    (f : Vertex n → Fin (2^B)) :
    ∃ a b c d, Rect a b c d ∧ f a = f b ∧ f a = f c ∧ f a = f d := by
  have h : (2*B+2)+(2*B+2) ≤ n := by omega
  obtain ⟨a,b,c,d,hr,h1,h2,h3⟩ :=
    compact_table_rectangle B (fun x => f (padWord h x))
  exact ⟨_, _, _, _, padWord_rect h hr, h1,h2,h3⟩

theorem equal_table_pair {B n : ℕ} (hn : B < n) (f : Vertex n → Fin (2^B)) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  classical
  have hc : Fintype.card (Fin (2^B)) < Fintype.card (Vertex n) := by
    simpa [Vertex, Fintype.card_fun] using (Nat.pow_lt_pow_right (by decide : 1 < 2) hn)
  obtain ⟨a,b,he,hn'⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  exact ⟨a,b,he,hn'⟩

end Graham
