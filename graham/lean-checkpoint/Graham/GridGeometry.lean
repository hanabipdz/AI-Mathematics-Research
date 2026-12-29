import Graham.TailEmbedding

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

/-- A horizontal and a slice direction are supported on disjoint prefix bits. -/
def fivePrefix {l b : ℕ} (x y : Vertex l) (u v : Vertex b) (a : Vertex 5) :
    Vertex (l+b) :=
  Fin.append (if a 3 then y else x) (if a 4 then v else u)

def fivePair {l b : ℕ} (x y : Vertex l) (u v : Vertex b) (a : Vertex 5) :
    Vertex (l+b) × Tail :=
  (fivePrefix x y u v a, tailOf (by decide : 3 ≤ 5) a)

private theorem if_bool_injective {α : Type*} {x y : α} (h : x ≠ y) :
    Function.Injective (fun q : Bool => if q then y else x) := by
  intro a b he
  cases a <;> cases b <;> simp_all

theorem fivePair_injective {l b : ℕ} {x y : Vertex l} {u v : Vertex b}
    (hxy : x ≠ y) (huv : u ≠ v) : Function.Injective (fivePair x y u v) := by
  intro a c h
  have hp : fivePrefix x y u v a = fivePrefix x y u v c := congrArg Prod.fst h
  have ht : tailOf (by decide : 3 ≤ 5) a = tailOf (by decide : 3 ≤ 5) c :=
    congrArg Prod.snd h
  have hl : (if a 3 then y else x) = (if c 3 then y else x) := by
    funext i
    simpa only [fivePrefix, Fin.append_left] using congrFun hp (Fin.castAdd b i)
  have hr : (if a 4 then v else u) = (if c 4 then v else u) := by
    funext i
    simpa only [fivePrefix, Fin.append_right] using congrFun hp (Fin.natAdd l i)
  have h3 := if_bool_injective hxy hl
  have h4 := if_bool_injective huv hr
  funext i
  fin_cases i
  · exact congrFun ht 0
  · exact congrFun ht 1
  · exact congrFun ht 2
  · exact h3
  · exact h4

theorem fivePrefix_sum {l b : ℕ} (x y : Vertex l) (u v : Vertex b)
    {a c d e : Vertex 5} (hr : Rect a c d e) (i : Fin (l+b)) :
    bitZ (fivePrefix x y u v a i) + bitZ (fivePrefix x y u v c i) =
      bitZ (fivePrefix x y u v d i) + bitZ (fivePrefix x y u v e i) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [fivePrefix, Fin.append_left] using
      bool_sum_map (fun q => (if q then y else x) j) _ _ _ _ (hr.2.2.2.2.2.2 3)
  · intro j
    simpa only [fivePrefix, Fin.append_right] using
      bool_sum_map (fun q => (if q then v else u) j) _ _ _ _ (hr.2.2.2.2.2.2 4)

def fivePoint {l b : ℕ} (co : WordCoordinates (l+b)) (s : ChoiceWords (l+b))
    (z : TailPick) (x y : Vertex l) (u v : Vertex b) (a : Vertex 5) :
    Vertex (after (l+b) 3) :=
  let w := fivePair x y u v a
  co.assemble (tailPoint s z w.1 w.2)

theorem fivePoint_rect {l b : ℕ} (co : WordCoordinates (l+b)) (s : ChoiceWords (l+b))
    (z : TailPick) (hs : ∀ i, Function.Injective (s i))
    (hz : ∀ i, Function.Injective (z i))
    {x y : Vertex l} {u v : Vertex b} (hxy : x ≠ y) (huv : u ≠ v)
    {a c d e : Vertex 5} (hr : Rect a c d e) :
    Rect (fivePoint co s z x y u v a) (fivePoint co s z x y u v c)
      (fivePoint co s z x y u v d) (fivePoint co s z x y u v e) := by
  have hi := fivePair_injective hxy huv
  apply tailPoint_rect hs hz (x := fivePair x y u v a) (y := fivePair x y u v c)
    (z := fivePair x y u v d) (w := fivePair x y u v e)
  · exact ⟨hi.ne hr.1, hi.ne hr.2.1, hi.ne hr.2.2.1, hi.ne hr.2.2.2.1,
      hi.ne hr.2.2.2.2.1, hi.ne hr.2.2.2.2.2.1⟩
  · exact fivePrefix_sum x y u v hr
  · intro i
    exact hr.2.2.2.2.2.2 ⟨i.val, by omega⟩

end Graham
