import Graham.Profiles

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Recover the two prefix indices and their oriented tail difference.
    Internal edges retain only the normalized difference. -/
def resolveKey : EdgeKey → ℕ × ℕ × Direction
  | .internal d => (0,0,d)
  | .horizontal d s => (if s then 2 else 0, if s then 3 else 1, d)
  | .slice d s => (if s then 1 else 0, if s then 3 else 2, d)
  | .diagonal p q u v => (p,q,diff u v)

def resolvePair (a b : Vertex 5) : ℕ × ℕ × Direction :=
  let p := prefix5 a
  let q := prefix5 b
  let u := tailOf (by decide : 3 ≤ 5) a
  let v := tailOf (by decide : 3 ≤ 5) b
  if p = q then (0,0,normal (diff u v))
  else if p ≤ q then (p,q,diff u v) else (q,p,diff v u)

/-- A finite check on pairs of vertices establishes the decoding identity. -/
theorem resolveKey_key5 : ∀ a b : Vertex 5,
    resolveKey (key5 0 a b) = resolvePair a b := by
  native_decide

theorem resolvePair_of_key_eq {a b c d : Vertex 5}
    (h : key5 0 a b = key5 0 c d) : resolvePair a b = resolvePair c d := by
  rw [← resolveKey_key5, ← resolveKey_key5, h]

end Graham
