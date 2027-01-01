import GrahamR.Extraction

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Two independent prefix coordinates and the three selected tail axes. -/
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
    {a c d e : Vertex 5} (hr : Rect a c d e) :
    Balance (fivePrefix x y u v a) (fivePrefix x y u v c)
      (fivePrefix x y u v d) (fivePrefix x y u v e) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [fivePrefix, Fin.append_left] using
      bool_sum_map (fun q => bitZ ((if q then y else x) j)) _ _ _ _ (hr.2.2.2.2.2.2 3)
  · intro j
    simpa only [fivePrefix, Fin.append_right] using
      bool_sum_map (fun q => bitZ ((if q then v else u) j)) _ _ _ _ (hr.2.2.2.2.2.2 4)

def fivePoint {l b n : ℕ} (E : TailEmbedding (l+b) n)
    (x y : Vertex l) (u v : Vertex b) (a : Vertex 5) : Vertex n :=
  E.point (fivePair x y u v a).1 (fivePair x y u v a).2

theorem fivePoint_injective {l b n : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} {u v : Vertex b} (hxy : x ≠ y) (huv : u ≠ v) :
    Function.Injective (fivePoint E x y u v) := by
  exact E.inj.comp (fivePair_injective hxy huv)

theorem fivePoint_rect {l b n : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} {u v : Vertex b} (hxy : x ≠ y) (huv : u ≠ v)
    {a c d e : Vertex 5} (hr : Rect a c d e) :
    Rect (fivePoint E x y u v a) (fivePoint E x y u v c)
      (fivePoint E x y u v d) (fivePoint E x y u v e) := by
  have hi := fivePair_injective hxy huv
  apply E.rect _ _ _ _ (hi.ne hr.1) (hi.ne hr.2.1) (hi.ne hr.2.2.1)
    (hi.ne hr.2.2.2.1) (hi.ne hr.2.2.2.2.1) (hi.ne hr.2.2.2.2.2.1)
  · exact fivePrefix_sum x y u v hr
  · intro i
    exact hr.2.2.2.2.2.2 ⟨i.val, by omega⟩

end GrahamR
