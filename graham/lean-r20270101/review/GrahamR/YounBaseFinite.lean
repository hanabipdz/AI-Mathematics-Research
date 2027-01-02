import GrahamR.YounAlgebra
import GrahamR.YounData
import GrahamR.YounRoutesData
namespace GrahamR.Youn2026
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def ell (k : ℕ) : ℕ := labels.getD k 0 / 2
def sign (k : ℕ) : Bool := labels.getD k 0 % 2 == 1

def testPairWith (ls : Array ℕ) (u v : ℕ) : Bool :=
  let l := fun k => ls.getD k 0 / 2
  let s := fun k => ls.getD k 0 % 2 == 1
  let w := u ^^^ v
  parity (l u &&& v) || parity (l v &&& u) || parity (l w &&& u) ||
    ((l u == l v) && (s u != s v)) ||
    ((l u == l w) && (s u != s w)) ||
    ((l v == l w) && (s v != s w))

def testPair (u v : ℕ) : Bool := testPairWith labels u v

def checkPairWith (ls : Array ℕ) (u v : ℕ) : Bool :=
  if u == 0 || v == 0 || (u &&& v != 0) then true else testPairWith ls u v

def boundsCheck (ls : Array ℕ) : Bool :=
  (List.range 8192).all fun k => ls.getD k 0 / 2 < 8192

def evenCheck (ls : Array ℕ) : Bool :=
  (List.range 8192).all fun k => parity ((ls.getD k 0 / 2) &&& k) == false

theorem bounds_ok : boundsCheck labels = true := by native_decide
theorem even_ok : evenCheck labels = true := by native_decide

def repsCheck (ls rs : Array ℕ) : Bool :=
  (List.range 192).all fun i =>
    (List.range 8192).all fun v => checkPairWith ls (rs.getD i 0) v

theorem reps_ok : repsCheck labels representatives = true := by native_decide

end GrahamR.Youn2026
