import Tree3TerminalCertificates

/-! Controlled pairs of terminal limbs. The first cherry leaves
one fork layer and at most four chains. -/
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.Terminal

namespace Code

theorem eta_code (p : Code) : (⟨p.a,p.x,p.b,p.y⟩ : Code) = p := by cases p; rfl

def normal (p : Code) : Prop :=
  p.y ≤ p.x ∧ (p.x = p.y → p.b ≤ p.a)

def norm (p : Code) : Code :=
  if p.x < p.y ∨ (p.x = p.y ∧ p.a < p.b) then p.flip else p

theorem norm_spec (p : Code) : p.norm.normal := by
  unfold norm normal
  split_ifs with h
  · simp only [flip]
    rcases h with h | ⟨he,hlt⟩
    · omega
    · exact ⟨by omega, by intro _; omega⟩
  · constructor
    · by_contra hlt
      apply h
      left
      omega
    · intro he
      by_contra hlt
      apply h
      right
      exact ⟨he, by omega⟩

theorem norm_valid {p : Code} (hp : p.valid) : p.norm.valid := by
  unfold norm
  split_ifs
  · exact ⟨hp.2.1,hp.1,hp.2.2.2,hp.2.2.1⟩
  · exact hp

theorem norm_cost (p : Code) : p.norm.cost = p.cost := by
  unfold norm
  split_ifs <;> simp only [cost,flip] <;> omega

theorem flip_flip (p : Code) : p.flip.flip = p := by cases p; rfl

theorem direct_flip_left {p q : Code} (h : p.flip.direct q) : p.direct q.flip := by
  unfold direct flip at h ⊢
  exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

theorem direct_flip_both {p q : Code} (h : p.flip.direct q.flip) : p.direct q := by
  unfold direct at h ⊢
  unfold flip at h
  exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

theorem norm_le {p q : Code} (h : p.norm.le q.norm) : p.le q := by
  unfold norm at h
  split_ifs at h with hp hq
  · rcases h with h|h
    · exact Or.inl (direct_flip_both h)
    · rw [flip_flip] at h
      exact Or.inr (direct_flip_left h)
  · rcases h with h|h
    · exact Or.inr (direct_flip_left h)
    · exact Or.inl (direct_flip_both h)
  · rcases h with h|h
    · exact Or.inr h
    · rw [flip_flip] at h
      exact Or.inl h
  · exact h

end Code

def encode (h c : Nat) (q : Code) : Mixed.Item :=
  if q.x = 0 then .fork ⟨0,q.a,q.b⟩
  else if q.y = 0 then
    if q.a < h then .chain (3+q.a) q.b else .chain (3+q.b) q.a
  else .chain (5+q.a) q.b

def pivot (h c : Nat) : Code := ⟨h,1,c,0⟩

theorem encode_cost {h c : Nat} (q : Code) (hv : q.valid) (hn : q.normal) :
    (encode h c q).cost = q.cost := by
  unfold encode
  unfold Code.cost
  split_ifs <;> simp only [Mixed.Item.cost,ForkCode.cost] <;>
    have hx := hv.1 <;> have hy := hv.2.1 <;>
    have hn' := hn.1 <;> omega

-- The linear inequalities include the positive stem of a cherry.
theorem encode_reflect {h c : Nat} (hh : 0 < h) (hs : h+c ≤ 3)
    (q r : Code) (hq : q.valid) (hr : r.valid)
    (nq : q.normal) (nr : r.normal)
    (aq : ¬ (pivot h c).le q) (ar : ¬ (pivot h c).le r)
    (he : (encode h c q).le (encode h c r)) : q.le r := by
  have qx := hq.1
  have qy := hq.2.1
  have qax := hq.2.2.1
  have qby := hq.2.2.2
  have rx := hr.1
  have ry := hr.2.1
  have rax := hr.2.2.1
  have rby := hr.2.2.2
  have hQdir : q.x = 1 → h ≤ q.a → q.b < c := by
    intro hx hle
    by_contra hlt
    have hx1 : 1 ≤ q.x := by rw [hx]
    have hcb : c ≤ q.b := Nat.le_of_not_gt hlt
    apply aq
    left
    unfold Code.direct pivot
    exact ⟨hle, hx1, hcb, Nat.zero_le _⟩
  have hQflip : q.y = 1 → h ≤ q.b → q.a < c := by
    intro hy hle
    by_contra hlt
    have hy1 : 1 ≤ q.y := by rw [hy]
    have hca : c ≤ q.a := Nat.le_of_not_gt hlt
    apply aq
    right
    unfold Code.direct Code.flip pivot
    exact ⟨hle, hy1, hca, Nat.zero_le _⟩
  have hRdir : r.x = 1 → h ≤ r.a → r.b < c := by
    intro hx hle
    by_contra hlt
    have hx1 : 1 ≤ r.x := by rw [hx]
    have hcb : c ≤ r.b := Nat.le_of_not_gt hlt
    apply ar
    left
    unfold Code.direct pivot
    exact ⟨hle, hx1, hcb, Nat.zero_le _⟩
  have hRflip : r.y = 1 → h ≤ r.b → r.a < c := by
    intro hy hle
    by_contra hlt
    have hy1 : 1 ≤ r.y := by rw [hy]
    have hca : c ≤ r.a := Nat.le_of_not_gt hlt
    apply ar
    right
    unfold Code.direct Code.flip pivot
    exact ⟨hle, hy1, hca, Nat.zero_le _⟩
  unfold Code.normal at nq nr
  unfold Code.le Code.direct Code.flip
  unfold encode at he
  split_ifs at he <;> simp only [Mixed.Item.le, ForkCode.le] at he
  all_goals
    try have hqapos : 0 < q.a := qax (by omega)
    try have hqbpos : 0 < q.b := qby (by omega)
    try have hrapos : 0 < r.a := rax (by omega)
    try have hrbpos : 0 < r.b := rby (by omega)
    try have hqba : q.b ≤ q.a := nq.2 (by omega)
    try have hrba : r.b ≤ r.a := nr.2 (by omega)
    try have hqb : q.b < c := hQdir (by omega) (by omega)
    try have hqa : q.a < c := hQflip (by omega) (by omega)
    try have hrb : r.b < c := hRdir (by omega) (by omega)
    try have hra : r.a < c := hRflip (by omega) (by omega)
    first
    | omega
    | (left; repeat constructor <;> omega)
    | (right; repeat constructor <;> omega)

theorem encode_allowed {h c : Nat} (hh : 0 < h) (hs : h+c ≤ 3)
    (q : Code) (hv : q.valid) (hn : q.normal) (ha : ¬ (pivot h c).le q) :
    (encode h c q).Allowed [0] (initial [0] (if h=3 then [4,5,6,7] else [3,4,6])) := by
  have qx := hv.1
  have qy := hv.2.1
  have qax := hv.2.2.1
  have qby := hv.2.2.2
  unfold Code.normal at hn
  by_cases hx : q.x = 0
  · have hy0 : q.y = 0 := by omega
    have hba : q.b ≤ q.a := hn.2 (by omega)
    unfold encode
    rw [if_pos hx]
    change ForkCode.Allowed [0] (initial [0] (if h=3 then [4,5,6,7] else [3,4,6]))
      (⟨0,q.a,q.b⟩ : ForkCode)
    unfold ForkCode.Allowed
    refine ⟨by simp, by simp, hba, ?_⟩
    intro cc hcc
    simp [initial] at hcc
  · have hqx1 : q.x = 1 := by omega
    have hqapos : 0 < q.a := qax hqx1
    by_cases hy : q.y = 0
    · by_cases hlt : q.a < h
      · unfold encode
        rw [if_neg hx, if_pos hy, if_pos hlt]
        change 3+q.a ∈ (if h=3 then [4,5,6,7] else [3,4,6])
        by_cases h3 : h = 3
        · rw [if_pos h3]
          have hqa12 : q.a = 1 ∨ q.a = 2 := by omega
          rcases hqa12 with hq1 | hq2
          · rw [hq1]; decide
          · rw [hq2]; decide
        · rw [if_neg h3]
          have hh12 : h = 1 ∨ h = 2 := by omega
          rcases hh12 with h1 | h2
          · omega
          · have hqa1 : q.a = 1 := by omega
            rw [hqa1]; decide
      · have hqage : h ≤ q.a := by omega
        have hqblt : q.b < c := by
          by_contra hcon
          apply ha
          left
          unfold Code.direct pivot
          exact ⟨hqage, by rw [hqx1], Nat.le_of_not_gt hcon, Nat.zero_le _⟩
        unfold encode
        rw [if_neg hx, if_pos hy, if_neg hlt]
        change 3+q.b ∈ (if h=3 then [4,5,6,7] else [3,4,6])
        by_cases h3 : h = 3
        · omega
        · rw [if_neg h3]
          have hqb_le1 : q.b ≤ 1 := by omega
          have hb01 : q.b = 0 ∨ q.b = 1 := by omega
          rcases hb01 with hb0 | hb1
          · rw [hb0]; decide
          · rw [hb1]; decide
    · have hqy1 : q.y = 1 := by omega
      have hqbpos : 0 < q.b := qby hqy1
      have hqba : q.b ≤ q.a := hn.2 (by omega)
      have hqx1le : 1 ≤ q.x := by rw [hqx1]
      have hqy1le : 1 ≤ q.y := by rw [hqy1]
      have hnot1 : ¬ (h ≤ q.a ∧ c ≤ q.b) := by
        intro hcon
        apply ha
        left
        unfold Code.direct pivot
        exact ⟨hcon.1, hqx1le, hcon.2, Nat.zero_le _⟩
      have hnot2 : ¬ (h ≤ q.b ∧ c ≤ q.a) := by
        intro hcon
        apply ha
        right
        unfold Code.direct Code.flip pivot
        exact ⟨hcon.1, hqy1le, hcon.2, Nat.zero_le _⟩
      have hdis1 : q.a < h ∨ q.b < c := by
        by_cases hle : h ≤ q.a
        · right
          by_contra hbc
          exact hnot1 ⟨hle, Nat.le_of_not_gt hbc⟩
        · left; omega
      have hdis2 : q.b < h ∨ q.a < c := by
        by_cases hle : h ≤ q.b
        · right
          by_contra hac
          exact hnot2 ⟨hle, Nat.le_of_not_gt hac⟩
        · left; omega
      unfold encode
      rw [if_neg hx, if_neg hy]
      change 5+q.a ∈ (if h=3 then [4,5,6,7] else [3,4,6])
      by_cases h3 : h = 3
      · rw [if_pos h3]
        have hqa12 : q.a = 1 ∨ q.a = 2 := by omega
        rcases hqa12 with hq1 | hq2
        · rw [hq1]; decide
        · rw [hq2]; decide
      · rw [if_neg h3]
        have hqa1 : q.a = 1 := by omega
        rw [hqa1]; decide

theorem cherry_left_tail {n h c : Nat} (hh : 0 < h) (hs : h+c ≤ 3)
    (q : Fin n → Code) (hv : ∀ i, (q i).valid) (hn : ∀ i, (q i).normal)
    (hc : ∀ i, (q i).cost ≤ 7+i.val)
    (ha : ∀ i, ¬ (pivot h c).le (q i))
    (hb : ∀ i j, i < j → ¬ (q i).le (q j)) :
    3+n ≤ TargetBound := by
  classical
  let p : Fin n → Mixed.Item := fun i => encode h c (q i)
  let ps := List.ofFn p
  have hf : Mixed.Fits 7 ps := by
    apply Mixed.fits_ofFn
    intro i
    change (encode h c (q i)).cost ≤ 7+i.val
    rw [encode_cost _ (hv i) (hn i)]
    exact hc i
  have hb' : Mixed.Bad ps := by
    apply List.pairwise_ofFn.mpr
    intro i j hij he
    exact hb i j hij (encode_reflect hh hs _ _ (hv i) (hv j)
      (hn i) (hn j) (ha i) (ha j) he)
  have hall (i : Fin n) : (p i).Allowed [0]
      (initial [0] (if h=3 then [4,5,6,7] else [3,4,6])) :=
    encode_allowed hh hs _ (hv i) (hn i) (ha i)
  have hall' : ∀ x ∈ ps, x.Allowed [0]
      (initial [0] (if h=3 then [4,5,6,7] else [3,4,6])) := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hall i
  have hlen : ps.length = n := by simp [ps]
  by_cases he : h=3
  · simp only [he, ↓reduceIte] at hall'
    have ht := Mixed.certificate_bound [0] [4,5,6,7] 7 1073741820 largeCert
      largeClosed largeInitial ps hf hb' hall'
    unfold TargetBound
    omega
  · simp only [he, ↓reduceIte] at hall'
    have ht := Mixed.certificate_bound [0] [3,4,6] 7 1572860 smallCert
      smallClosed smallInitial ps hf hb' hall'
    unfold TargetBound
    omega

theorem cherry_normal_bound {n : Nat} (p : Fin (n+1) → Code)
    (hp : Controlled 6 p) (hn : ∀ i, (p i).normal)
    (hx : (p 0).x=1) (hy : (p 0).y=0) :
    2+(n+1) ≤ TargetBound := by
  have hh : 0 < (p 0).a := (hp.1 0).1.2.2.1 hx
  have hs : (p 0).a+(p 0).b ≤ 3 := by
    have ht := (hp.1 0).2
    unfold Code.cost at ht
    change 1+(p 0).a+(p 0).b+2*(p 0).x+2*(p 0).y ≤ 6+0 at ht
    omega
  have he : p 0 = pivot (p 0).a (p 0).b := by
    calc
      p 0 = ⟨(p 0).a,(p 0).x,(p 0).b,(p 0).y⟩ := (Code.eta_code _).symm
      _ = _ := by rw [hx,hy]; rfl
  let q : Fin n → Code := fun i => p i.succ
  have ha (i : Fin n) : ¬ (pivot (p 0).a (p 0).b).le (q i) := by
    rw [← he]
    exact hp.2 0 i.succ (by change 0 < i.val+1; omega)
  have hc (i : Fin n) : (q i).cost ≤ 7+i.val := by
    have ht := (hp.1 i.succ).2
    change (q i).cost ≤ 6+(i.val+1) at ht
    omega
  have ht := cherry_left_tail hh hs q (fun i => (hp.1 i.succ).1)
    (fun i => hn i.succ) hc ha (by
      intro i j hij
      exact hp.2 i.succ j.succ (by simpa using hij))
  omega

theorem cherry_first_bound : CherryFirstBound := by
  intro n p hp hch
  let q : Fin (n+1) → Code := fun i => (p i).norm
  have hq : Controlled 6 q := by
    constructor
    · intro i
      exact ⟨Code.norm_valid (hp.1 i).1,by
        change (p i).norm.cost ≤ 6+i.val
        rw [Code.norm_cost]
        exact (hp.1 i).2⟩
    · intro i j hij he
      exact hp.2 i j hij (Code.norm_le he)
  have hn (i : Fin (n+1)) : (q i).normal := Code.norm_spec _
  have hc : 0 < (q 0).x+(q 0).y := by
    change 0 < (p 0).norm.x + (p 0).norm.y
    unfold Code.norm
    split_ifs with hp
    · simp only [Code.flip]
      omega
    · omega
  have hqv : (p 0).norm.valid := (hq.1 0).1
  have hqcost : (p 0).norm.cost ≤ 6 := by
    simpa using (hq.1 0).2
  have hqpos : 0 < (p 0).norm.x + (p 0).norm.y := by
    simpa using hc
  have hqn : (p 0).norm.normal := hn 0
  unfold Code.normal at hqn
  have h1 : (q 0).x=1 := by
    change (p 0).norm.x = 1
    have hxle := hqv.1
    have hyle := hqv.2.1
    have hyle' : (p 0).norm.y ≤ (p 0).norm.x := hqn.1
    omega
  have h2 : (q 0).y=0 := by
    change (p 0).norm.y = 0
    by_contra h
    have hy1 : (p 0).norm.y = 1 := by
      have := hqv.2.1; omega
    have ha0 : 0 < (p 0).norm.a := hqv.2.2.1 (by rw [h1])
    have hb0 : 0 < (p 0).norm.b := hqv.2.2.2 hy1
    unfold Code.cost at hqcost
    omega
  exact cherry_normal_bound q hq hn h1 h2

theorem arithmetic_bound : ArithmeticBound :=
  arithmetic_of_cherry cherry_first_bound

end WeakTree3.Terminal
