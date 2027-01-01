import Graham.LRATSupport

namespace GrahamR.ParallelFinite
open Std.Tactic.BVDecide

/-- Decode a compact base-32 variable-length integer. -/
def traceDigit (b : UInt8) : ℕ :=
  let n := b.toNat
  if n == 45 then 62 else if n == 95 then 63
  else if n ≥ 97 then n - 97 + 36
  else if n ≥ 65 then n - 65 + 10 else n - 48

def readTraceVar (bs : ByteArray) (start : ℕ) : ℕ × ℕ := Id.run do
  let mut pos := start
  let mut acc := 0
  let mut scale := 1
  for _ in [:8] do
    let d := traceDigit (bs.get! pos)
    pos := pos + 1
    acc := acc + (d % 32) * scale
    if d < 32 then return (acc,pos)
    scale := scale * 32
  return (acc,pos)

/-- Decode consecutive RUP additions. The checker independently validates
    the resulting actions. -/
def decodeTrace (s : String) (count first : ℕ) : Array LRAT.IntAction := Id.run do
  let bs := s.toUTF8
  let mut pos := 0
  let mut actions := #[]
  for j in [:count] do
    let (len,p₁) := readTraceVar bs pos
    pos := p₁
    let mut clause := #[]
    for _ in [:len] do
      let (z,p) := readTraceVar bs pos
      pos := p
      -- CNF.convertLRAT lifts every original variable by one.
      let v : ℤ := ((z / 2 + 1 : ℕ) : ℤ)
      clause := clause.push (if z % 2 == 1 then -v else v)
    let (num,p₂) := readTraceVar bs pos
    pos := p₂
    let mut hints := #[]
    for _ in [:num] do
      let (delta,p) := readTraceVar bs pos
      pos := p
      hints := hints.push (first + j - delta)
    let id := first + j
    actions := actions.push (if len == 0 then .addEmpty id hints else .addRup id clause hints)
  return actions

end GrahamR.ParallelFinite
