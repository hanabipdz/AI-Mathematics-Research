import Tree3ShapeOrder

/-!
Symbolic construction of the known lower bound. The list contains 58
blocks, not 844 trillion trees. An index is decoded by subtraction of
block lengths; the finite checks only inspect the block boundaries.
-/
namespace WeakTree3

inductive Block where
  | star
  | q
  | forks (h b hi : Nat)
  | paths (n : Nat)
  deriving DecidableEq, Repr

namespace Block

def count : Block → Nat
  | .star => 1
  | .q => 1
  | .forks _ b hi => hi+1-b
  | .paths n => n

def atShape : Block → Nat → Shape
  | .star, _ => .star3
  | .q, _ => .q
  | .forks h b hi, i => .fork h (hi-i) b
  | .paths n, i => .path (n-1-i)

def wf : Block → Bool
  | .forks _ b hi => decide (1 ≤ b ∧ b ≤ hi)
  | .paths n => decide (0 < n)
  | _ => true

theorem at_valid (b : Block) (hw : b.wf = true) {i : Nat} (hi : i < b.count) :
    (b.atShape i).valid := by
  cases b with
  | star => trivial
  | q => trivial
  | paths n => trivial
  | forks h a z =>
      simp only [wf,decide_eq_true_eq] at hw
      simp only [count] at hi
      simp only [atShape,Shape.valid]
      omega

theorem at_size_le (b : Block) (i : Nat) : (b.atShape i).size ≤ (b.atShape 0).size := by
  cases b <;> simp only [atShape,Shape.size,Nat.sub_zero] <;> omega

theorem at_rank_le (b : Block) (i : Nat) : (b.atShape i).rank ≤ (b.atShape 0).rank := by
  cases b <;> simp only [atShape,Shape.rank,Nat.sub_zero] <;> omega

theorem at_rank_ge_last (b : Block) {i : Nat} (hi : i < b.count) :
    (b.atShape (b.count-1)).rank ≤ (b.atShape i).rank := by
  cases b <;> simp only [count,atShape,Shape.rank] at hi ⊢ <;> omega

theorem at_rank_strict (b : Block) (hw : b.wf = true) {i j : Nat}
    (hij : i < j) (hj : j < b.count) : (b.atShape j).rank < (b.atShape i).rank := by
  cases b <;> simp only [count,wf,decide_eq_true_eq] at hw hj <;>
    simp only [atShape,Shape.rank] <;> omega

end Block

def total : List Block → Nat
  | [] => 0
  | b::bs => b.count + total bs

def decodeShape : List Block → Nat → Shape
  | [], _ => .path 0
  | b::bs, i => if i < b.count then b.atShape i else decodeShape bs (i-b.count)

-- Check all cross-block comparisons at endpoints, plus each initial budget.
def good : Nat → List Block → Bool
  | _, [] => true
  | t, b::bs =>
      decide (0 < b.count ∧ (b.atShape 0).size ≤ t) &&
      (b.wf && (bs.all (fun c => decide ((c.atShape 0).rank < (b.atShape (b.count-1)).rank)) &&
      good (t+b.count) bs))

theorem good_cons {t : Nat} {b : Block} {bs : List Block}
    (h : good t (b::bs) = true) :
    (0 < b.count ∧ (b.atShape 0).size ≤ t) ∧ b.wf = true ∧
      (∀ c ∈ bs, (c.atShape 0).rank < (b.atShape (b.count-1)).rank) ∧
      good (t+b.count) bs = true := by
  simpa only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using h

theorem select_block (bs : List Block) {i : Nat} (hi : i < total bs) :
    ∃ b ∈ bs, ∃ j : Nat, j < b.count ∧ decodeShape bs i = b.atShape j := by
  induction bs generalizing i with
  | nil => simp [total] at hi
  | cons b bs ih =>
      by_cases hb : i < b.count
      · exact ⟨b,by simp,i,hb,by simp [decodeShape,hb]⟩
      · have htotal : i-b.count < total bs := by simp only [total] at hi <;> omega
        obtain ⟨c,hc,j,hj,he⟩ := ih htotal
        exact ⟨c,by simp [hc],j,hj,by simpa [decodeShape,hb] using he⟩

theorem select_size_valid (bs : List Block) {t i : Nat}
    (hg : good t bs = true) (hi : i < total bs) :
    (decodeShape bs i).valid ∧ (decodeShape bs i).size ≤ t+i := by
  induction bs generalizing t i with
  | nil => simp [total] at hi
  | cons b bs ih =>
      obtain ⟨⟨hpos,hs⟩,hw,hcross,hrest⟩ := good_cons hg
      by_cases hb : i < b.count
      · simp only [decodeShape,if_pos hb]
        exact ⟨b.at_valid hw hb,by have h := b.at_size_le i <;> omega⟩
      · have htotal : i-b.count < total bs := by simp only [total] at hi <;> omega
        have hh := ih hrest htotal
        simp only [decodeShape,if_neg hb]
        exact ⟨hh.1,by have := hh.2 <;> omega⟩

theorem select_rank_strict (bs : List Block) {t i j : Nat}
    (hg : good t bs = true) (hij : i < j) (hj : j < total bs) :
    (decodeShape bs j).rank < (decodeShape bs i).rank := by
  induction bs generalizing t i j with
  | nil => simp [total] at hj
  | cons b bs ih =>
      obtain ⟨⟨hpos,hs⟩,hw,hcross,hrest⟩ := good_cons hg
      by_cases hjb : j < b.count
      · have hib : i < b.count := by omega
        simpa only [decodeShape,if_pos hib,if_pos hjb] using b.at_rank_strict hw hij hjb
      · have hjrest : j-b.count < total bs := by simp only [total] at hj <;> omega
        by_cases hib : i < b.count
        · obtain ⟨c,hc,k,hk,he⟩ := select_block bs hjrest
          have h₁ := c.at_rank_le k
          have h₂ := hcross c hc
          have h₃ := b.at_rank_ge_last hib
          simp only [decodeShape,if_neg hjb,if_pos hib,he]
          omega
        · have hlt : i-b.count < j-b.count := by omega
          simpa only [decodeShape,if_neg hib,if_neg hjb] using ih hrest hlt hjrest

def lowerBlocks : List Block := [
  .star,
  .q,
  .forks 3 1 1,
  .forks 2 2 2,
  .forks 2 1 4,
  .forks 1 5 5,
  .forks 1 4 7,
  .forks 1 3 12,
  .forks 1 2 23,
  .forks 1 1 46,
  .forks 0 47 47,
  .forks 0 46 49,
  .forks 0 45 54,
  .forks 0 44 65,
  .forks 0 43 88,
  .forks 0 42 135,
  .forks 0 41 230,
  .forks 0 40 421,
  .forks 0 39 804,
  .forks 0 38 1571,
  .forks 0 37 3106,
  .forks 0 36 6177,
  .forks 0 35 12320,
  .forks 0 34 24607,
  .forks 0 33 49182,
  .forks 0 32 98333,
  .forks 0 31 196636,
  .forks 0 30 393243,
  .forks 0 29 786458,
  .forks 0 28 1572889,
  .forks 0 27 3145752,
  .forks 0 26 6291479,
  .forks 0 25 12582934,
  .forks 0 24 25165845,
  .forks 0 23 50331668,
  .forks 0 22 100663315,
  .forks 0 21 201326610,
  .forks 0 20 402653201,
  .forks 0 19 805306384,
  .forks 0 18 1610612751,
  .forks 0 17 3221225486,
  .forks 0 16 6442450957,
  .forks 0 15 12884901900,
  .forks 0 14 25769803787,
  .forks 0 13 51539607562,
  .forks 0 12 103079215113,
  .forks 0 11 206158430216,
  .forks 0 10 412316860423,
  .forks 0 9 824633720838,
  .forks 0 8 1649267441669,
  .forks 0 7 3298534883332,
  .forks 0 6 6597069766659,
  .forks 0 5 13194139533314,
  .forks 0 4 26388279066625,
  .forks 0 3 52776558133248,
  .forks 0 2 105553116266495,
  .forks 0 1 211106232532990,
  .paths 422212465065982
]

set_option maxRecDepth 10000 in
theorem lowerBlocks_good : good 4 lowerBlocks = true := by native_decide

theorem lowerBlocks_total : total lowerBlocks = 844424930131960 := by native_decide

def lowerSequence (i : Fin 844424930131960) : RootedTree :=
  (decodeShape lowerBlocks i.val).tree

theorem lowerSequence_bad : BadSequence lowerSequence := by
  constructor
  · intro i
    have hidx : i.val < total lowerBlocks := by rw [lowerBlocks_total]; exact i.isLt
    have hv := select_size_valid lowerBlocks lowerBlocks_good hidx
    change (decodeShape lowerBlocks i.val).size ≤ i.val+4
    omega
  · intro i j hij he
    have hj : j.val < total lowerBlocks := by rw [lowerBlocks_total]; exact j.isLt
    have hlt : i.val < j.val := hij
    have hi : i.val < total lowerBlocks := by omega
    have hvi := select_size_valid lowerBlocks lowerBlocks_good hi
    have hvj := select_size_valid lowerBlocks lowerBlocks_good hj
    have hsi : (decodeShape lowerBlocks i.val).size ≤ 1000000000000000 := by
      have hh := i.isLt
      have hs := hvi.2
      omega
    have hsj : (decodeShape lowerBlocks j.val).size ≤ 1000000000000000 := by
      have hh := j.isLt
      have hs := hvj.2
      omega
    have hkey := select_rank_strict lowerBlocks lowerBlocks_good hlt hj
    have hmono := Shape.rank_of_embedding hvi.1 hvj.1 hsi hsj he
    omega

/-- The known lower bound, with the full symbolic sequence supplied. -/
theorem weakTree3_lower : LowerConstructionObligation :=
  ⟨lowerSequence,lowerSequence_bad⟩

/-- Only the upper-bound classification remains as an explicit assumption. -/
theorem exact_of_classification (upper : ClassificationObligation) :
    ClaimedValue 844424930131960 :=
  exact_of_completed_obligations weakTree3_lower upper

end WeakTree3
