import Tree3F122Cross
import Tree3Certificates

/-! Arithmetic bound for Controlled 7 normal Terminal codes. -/
set_option maxHeartbeats 20000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3
namespace Thin122
open RootedTree

theorem plain_tail_colored (a0 b0 t n : Nat)
    (ht : 1 ≤ 4 * (a0 + b0) + t)
    (q : Fin n → Terminal.Code)
    (hvalid : ∀ i, (q i).valid)
    (hcost : ∀ i, (q i).cost ≤ t + i.val)
    (hs : ∀ i, (q i).a < a0 ∨ (q i).b < b0)
    (hbad : ∀ i j, i < j → ¬ (q i).le (q j)) :
    4 * (a0 + b0) + t - 1 + n ≤
      (4 * (a0 + b0) + t) * 2 ^ (4 * (a0 + b0)) := by
  classical
  let K := 4 * (a0 + b0)
  let tag : Fin n → Nat := fun i => Terminal.stripTag a0 (q i)
  let level : Fin n → Nat := fun i => Terminal.stripLevel a0 (q i)
  have hk : ∀ i, tag i < K := by
    intro i
    exact Terminal.strip_tag_lt a0 b0 (q i) (hvalid i) (hs i)
  have hlev : ∀ i, level i ≤ (q i).cost := by
    intro i
    unfold level Terminal.stripLevel Terminal.Code.cost
    split_ifs <;> omega
  have hc : ∀ i, tag i + level i ≤ (K + t - 1) + i.val := by
    intro i
    have h1 := hk i
    have h2 := hlev i
    have h3 := hcost i
    have hKpos : 1 ≤ K := by
      unfold K; omega
    omega
  have hd : ∀ i j, i < j → tag i = tag j → level j < level i := by
    intro i j hij he
    by_contra hn
    have hle : level i ≤ level j := Nat.le_of_not_gt hn
    have hdir : (q i).direct (q j) :=
      Terminal.strip_compare a0 (q i) (q j) (hvalid i) (hvalid j) he
        (by simpa [level] using hle)
    exact hbad i j hij (Or.inl hdir)
  have hh := colored_desc_bound (n := n) (t := K + t - 1) (K := K)
    tag level hk hc hd
  have hKt : K + t - 1 + 1 = K + t := Nat.sub_add_cancel (by simpa [K] using ht)
  rw [hKt] at hh
  simpa [K] using hh

theorem y1_chain_le (h c : Nat) (hpos : 1 ≤ h) (hsum : h + c ≤ 4)
    (hne : ¬ (h = 4 ∧ c = 0))
    {a b A B : Nat}
    (hv : 0 < b ∧ 0 < a ∧ 0 < B ∧ 0 < A)
    (hba : b ≤ a) (hBA : B ≤ A)
    (hA1 : a < h ∨ b < c) (hA2 : b < h ∨ a < c)
    (hB1 : A < h ∨ B < c) (hB2 : B < h ∨ A < c)
    (hle : a + b ≤ A + B) : a ≤ A ∧ b ≤ B := by
  have hle4 : h ≤ 4 := by omega
  have hc4 : c ≤ 4 := by omega
  interval_cases h <;> interval_cases c <;> omega

theorem fork_allowed_zero (L : List Nat) (a b : Nat) (hba : b ≤ a) :
    Mixed.Item.Allowed [0] (initial [0] L) (.fork ⟨0, a, b⟩) := by
  simp [Mixed.Item.Allowed, ForkCode.Allowed, initial, hba]

theorem chain_allowed_mem (L : List Nat) (d j : Nat) (hd : d ∈ L) :
    Mixed.Item.Allowed [0] (initial [0] L) (.chain d j) := by
  simp [Mixed.Item.Allowed, initial, hd]

theorem mem_4567 {d : Nat} (h1 : 4 ≤ d) (h2 : d ≤ 7) :
    d ∈ ([4, 5, 6, 7] : List Nat) := by
  have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp

theorem mem_456 {d : Nat} (h1 : 4 ≤ d) (h2 : d ≤ 6) :
    d ∈ ([4, 5, 6] : List Nat) := by
  have : d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases this with rfl | rfl | rfl <;> simp

noncomputable def encY (h c : Nat) (q : Terminal.Code) : Mixed.Item :=
  if q.x = 0 then .fork ⟨0, q.a, q.b⟩
  else if q.a < h then .chain (3 + q.a) q.b
  else .chain (3 + q.b + h) (q.a - h)

noncomputable def enc4 (h c : Nat) (q : Terminal.Code) : Mixed.Item :=
  if q.x = 0 then .fork ⟨0, q.a, q.b⟩
  else if q.y = 0 then
    if q.a < h then .chain (3 + q.a) q.b
    else .chain (3 + q.b + h) (q.a - h)
  else .chain 7 (q.a + q.b - 2)

theorem encY_cost {h c : Nat} {q : Terminal.Code} (hv : q.valid) (hn : q.normal)
    (hy : q.x = 0 ∨ q.y = 0) : (encY h c q).cost = q.cost := by
  have hxle := hv.1
  have hyle := hv.2.1
  by_cases hx : q.x = 0
  · have hy0 : q.y = 0 := by have := hn.1; omega
    simp [encY, hx, hy0, Mixed.Item.cost, ForkCode.cost, Terminal.Code.cost]
  · have hx1 : q.x = 1 := by omega
    have hy0 : q.y = 0 := by rcases hy with h | h; omega; exact h
    by_cases ha : q.a < h
    · simp [encY, hx, ha, Mixed.Item.cost, Terminal.Code.cost, hx1, hy0]; omega
    · have hle : h ≤ q.a := by omega
      simp [encY, hx, ha, Mixed.Item.cost, Terminal.Code.cost, hx1, hy0]; omega

theorem enc4_cost {h c : Nat} {q : Terminal.Code} (hv : q.valid) (hn : q.normal) :
    (enc4 h c q).cost = q.cost := by
  have hxle := hv.1
  have hyle := hv.2.1
  by_cases hx : q.x = 0
  · have hy0 : q.y = 0 := by have := hn.1; omega
    simp [enc4, hx, hy0, Mixed.Item.cost, ForkCode.cost, Terminal.Code.cost]
  · have hx1 : q.x = 1 := by omega
    by_cases hy : q.y = 0
    · by_cases ha : q.a < h
      · simp [enc4, hx, hy, ha, Mixed.Item.cost, Terminal.Code.cost, hx1]; omega
      · simp [enc4, hx, hy, ha, Mixed.Item.cost, Terminal.Code.cost, hx1]; omega
    · have hy1 : q.y = 1 := by omega
      have hapos : 0 < q.a := hv.2.2.1 hx1
      have hbpos : 0 < q.b := hv.2.2.2 hy1
      simp [enc4, hx, hy, Mixed.Item.cost, Terminal.Code.cost, hx1, hy1]; omega

theorem encY_allowed {h c : Nat} {q : Terminal.Code}
    (hv : q.valid) (hn : q.normal) (hy : q.x = 0 ∨ q.y = 0)
    (hpos : 1 ≤ h) (hhc : h + c ≤ 5)
    (hbranch : q.x = 1 → h ≤ q.a → q.b < c) :
    (encY h c q).Allowed [0] (initial [0] [4, 5, 6, 7]) := by
  have hxle := hv.1
  by_cases hx : q.x = 0
  · have hy0 : q.y = 0 := by have := hn.1; omega
    have hba : q.b ≤ q.a := by have := hn.2 (by omega); exact this
    rw [show encY h c q = .fork ⟨0, q.a, q.b⟩ from by simp [encY, hx]]
    exact fork_allowed_zero [4,5,6,7] q.a q.b hba
  · have hx1 : q.x = 1 := by omega
    have hapos : 1 ≤ q.a := by have := hv.2.2.1 hx1; omega
    by_cases ha : q.a < h
    · have hd : 3 + q.a ∈ ([4,5,6,7] : List Nat) :=
        mem_4567 (by omega) (by omega)
      rw [show encY h c q = .chain (3 + q.a) q.b from by simp [encY, hx, ha]]
      exact chain_allowed_mem _ _ _ hd
    · have hle : h ≤ q.a := by omega
      have hbc : q.b < c := hbranch hx1 hle
      have hd : 3 + q.b + h ∈ ([4,5,6,7] : List Nat) :=
        mem_4567 (by omega) (by omega)
      rw [show encY h c q = .chain (3 + q.b + h) (q.a - h) from by simp [encY, hx, ha]]
      exact chain_allowed_mem _ _ _ hd

theorem enc4_allowed {h c : Nat} {q : Terminal.Code}
    (hv : q.valid) (hn : q.normal)
    (hpos : 1 ≤ h) (hhc : h + c ≤ 5)
    (hbranch : q.x = 1 → h ≤ q.a → q.b < c) :
    (enc4 h c q).Allowed [0] (initial [0] [4, 5, 6, 7]) := by
  have hxle := hv.1
  have hyle := hv.2.1
  by_cases hx : q.x = 0
  · have hy0 : q.y = 0 := by have := hn.1; omega
    have hba : q.b ≤ q.a := by have := hn.2 (by omega); exact this
    rw [show enc4 h c q = .fork ⟨0, q.a, q.b⟩ from by simp [enc4, hx]]
    exact fork_allowed_zero [4,5,6,7] q.a q.b hba
  · have hx1 : q.x = 1 := by omega
    by_cases hy : q.y = 0
    · have hapos : 1 ≤ q.a := by have := hv.2.2.1 hx1; omega
      by_cases ha : q.a < h
      · have hd : 3 + q.a ∈ ([4,5,6,7] : List Nat) :=
          mem_4567 (by omega) (by omega)
        rw [show enc4 h c q = .chain (3 + q.a) q.b from by simp [enc4, hx, hy, ha]]
        exact chain_allowed_mem _ _ _ hd
      · have hle : h ≤ q.a := by omega
        have hbc : q.b < c := hbranch hx1 hle
        have hd : 3 + q.b + h ∈ ([4,5,6,7] : List Nat) :=
          mem_4567 (by omega) (by omega)
        rw [show enc4 h c q = .chain (3 + q.b + h) (q.a - h) from by simp [enc4, hx, hy, ha]]
        exact chain_allowed_mem _ _ _ hd
    · have hy1 : q.y = 1 := by omega
      rw [show enc4 h c q = .chain 7 (q.a + q.b - 2) from by simp [enc4, hx, hy]]
      exact chain_allowed_mem _ _ _ (by simp)

theorem encY_le {h c : Nat} (hpos : 1 ≤ h) (hhc : h + c ≤ 5)
    {q r : Terminal.Code}
    (hvq : q.valid) (hnq : q.normal) (hvr : r.valid) (hnr : r.normal)
    (hyq : q.x = 0 ∨ q.y = 0) (hyr : r.x = 0 ∨ r.y = 0)
    (hbq : q.x = 1 → h ≤ q.a → q.b < c)
    (hbr : r.x = 1 → h ≤ r.a → r.b < c)
    (hle : (encY h c q).le (encY h c r)) : q.le r := by
  have hxle := hvq.1
  have hrxle := hvr.1
  by_cases hxq : q.x = 0
  · by_cases hxr : r.x = 0
    · have hq0 : q.y = 0 := by have := hnq.1; omega
      have hr0 : r.y = 0 := by have := hnr.1; omega
      simp only [encY, hxq, hxr, if_true, Mixed.Item.le, ForkCode.le] at hle
      rcases hle with ⟨_, hqa, hqb⟩
      left
      exact ⟨hqa, by omega, hqb, by omega⟩
    · have hxr1 : r.x = 1 := by omega
      have hqred : encY h c q = .fork ⟨0, q.a, q.b⟩ := by simp [encY, hxq]
      by_cases hra : r.a < h
      · have hrred : encY h c r = .chain (3 + r.a) r.b := by simp [encY, hxr, hra]
        rw [hqred, hrred] at hle
        simp [Mixed.Item.le] at hle
      · have hrred : encY h c r = .chain (3 + r.b + h) (r.a - h) := by simp [encY, hxr, hra]
        rw [hqred, hrred] at hle
        simp [Mixed.Item.le] at hle
  · have hxq1 : q.x = 1 := by omega
    have hqy0 : q.y = 0 := by rcases hyq with h | h; omega; exact h
    by_cases hxr : r.x = 0
    · have hrred : encY h c r = .fork ⟨0, r.a, r.b⟩ := by simp [encY, hxr]
      by_cases hqa : q.a < h
      · have hqred : encY h c q = .chain (3 + q.a) q.b := by simp [encY, hxq, hqa]
        rw [hqred, hrred] at hle
        simp [Mixed.Item.le] at hle
      · have hqred : encY h c q = .chain (3 + q.b + h) (q.a - h) := by simp [encY, hxq, hqa]
        rw [hqred, hrred] at hle
        simp [Mixed.Item.le] at hle
    · have hxr1 : r.x = 1 := by omega
      have hry0 : r.y = 0 := by rcases hyr with h | h; omega; exact h
      by_cases hqa : q.a < h <;> by_cases hra : r.a < h
      · simp only [encY, hxq, hxr, hqa, hra, if_true, if_false, Mixed.Item.le] at hle
        rcases hle with ⟨heq, hlev⟩
        have haeq : q.a = r.a := by omega
        left
        exact ⟨by omega, by omega, hlev, by omega⟩
      · simp only [encY, hxq, hxr, hqa, hra, if_true, if_false, Mixed.Item.le] at hle
        rcases hle with ⟨heq, hlev⟩
        have hbc := hbr hxr1 (by omega)
        omega
      · simp only [encY, hxq, hxr, hqa, hra, if_true, if_false, Mixed.Item.le] at hle
        rcases hle with ⟨heq, hlev⟩
        have hbc := hbq hxq1 (by omega)
        omega
      · simp only [encY, hxq, hxr, hqa, hra, if_true, if_false, Mixed.Item.le] at hle
        rcases hle with ⟨heq, hlev⟩
        have hbeq : q.b = r.b := by omega
        have hale : q.a ≤ r.a := by omega
        left
        exact ⟨hale, by omega, by omega, by omega⟩

theorem enc4_le {h c : Nat} (hpos : 1 ≤ h) (hhc : h + c ≤ 4)
    (hne : ¬ (h = 4 ∧ c = 0))
    {q r : Terminal.Code}
    (hvq : q.valid) (hnq : q.normal) (hvr : r.valid) (hnr : r.normal)
    (hAq : q.x = 1 → (q.a < h ∨ q.b < c))
    (hAr : r.x = 1 → (r.a < h ∨ r.b < c))
    (hBq : q.x = 1 → q.y = 1 → (q.b < h ∨ q.a < c))
    (hBr : r.x = 1 → r.y = 1 → (r.b < h ∨ r.a < c))
    (hle : (enc4 h c q).le (enc4 h c r)) : q.le r := by
  have hxle := hvq.1
  have hrxle := hvr.1
  have hqyle := hvq.2.1
  have hryle := hvr.2.1
  by_cases hqx0 : q.x = 0
  · have hqy0 : q.y = 0 := by have := hnq.1; omega
    by_cases hrx0 : r.x = 0
    · have hry0 : r.y = 0 := by have := hnr.1; omega
      have hqred : enc4 h c q = .fork ⟨0, q.a, q.b⟩ := by simp [enc4, hqx0]
      have hrred : enc4 h c r = .fork ⟨0, r.a, r.b⟩ := by simp [enc4, hrx0]
      rw [hqred, hrred] at hle
      simp only [Mixed.Item.le, ForkCode.le] at hle
      rcases hle with ⟨_, hqa, hqb⟩
      left; exact ⟨hqa, by omega, hqb, by omega⟩
    · have hrx1 : r.x = 1 := by omega
      have hqred : enc4 h c q = .fork ⟨0, q.a, q.b⟩ := by simp [enc4, hqx0]
      by_cases hry0 : r.y = 0
      · by_cases hra : r.a < h
        · have hrred : enc4 h c r = .chain (3 + r.a) r.b := by simp [enc4, hrx0, hry0, hra]
          rw [hqred, hrred] at hle; simp [Mixed.Item.le] at hle
        · have hrred : enc4 h c r = .chain (3 + r.b + h) (r.a - h) := by simp [enc4, hrx0, hry0, hra]
          rw [hqred, hrred] at hle; simp [Mixed.Item.le] at hle
      · have hry1 : r.y = 1 := by omega
        have hrred : enc4 h c r = .chain 7 (r.a + r.b - 2) := by simp [enc4, hrx0, hry0]
        rw [hqred, hrred] at hle; simp [Mixed.Item.le] at hle
  · have hqx1 : q.x = 1 := by omega
    by_cases hrx0 : r.x = 0
    · have hry0 : r.y = 0 := by have := hnr.1; omega
      have hrred : enc4 h c r = .fork ⟨0, r.a, r.b⟩ := by simp [enc4, hrx0]
      by_cases hqy0 : q.y = 0
      · by_cases hqa : q.a < h
        · have hqred : enc4 h c q = .chain (3 + q.a) q.b := by simp [enc4, hqx0, hqy0, hqa]
          rw [hqred, hrred] at hle; simp [Mixed.Item.le] at hle
        · have hqred : enc4 h c q = .chain (3 + q.b + h) (q.a - h) := by simp [enc4, hqx0, hqy0, hqa]
          rw [hqred, hrred] at hle; simp [Mixed.Item.le] at hle
      · have hqy1 : q.y = 1 := by omega
        have hqred : enc4 h c q = .chain 7 (q.a + q.b - 2) := by simp [enc4, hqx0, hqy0]
        rw [hqred, hrred] at hle; simp [Mixed.Item.le] at hle
    · have hrx1 : r.x = 1 := by omega
      by_cases hqy0 : q.y = 0 <;> by_cases hry0 : r.y = 0
      · -- both one-cherry: reduce to encY
        have heq : enc4 h c q = encY h c q := by simp [enc4, encY, hqx0, hqy0]
        have her : enc4 h c r = encY h c r := by simp [enc4, encY, hrx0, hry0]
        rw [heq, her] at hle
        exact encY_le hpos (by omega) hvq hnq hvr hnr
          (Or.inr hqy0) (Or.inr hry0)
          (by intro hx hle'; rcases hAq hx with h | h; omega; exact h)
          (by intro hx hle'; rcases hAr hx with h | h; omega; exact h)
          hle
      · -- q one-cherry, r two-cherry
        have hqred : enc4 h c q = encY h c q := by simp [enc4, encY, hqx0, hqy0]
        have hqy1' : r.y = 1 := by omega
        have hrred : enc4 h c r = .chain 7 (r.a + r.b - 2) := by simp [enc4, hrx0, hry0]
        rw [hqred, hrred] at hle
        by_cases hqa : q.a < h
        · have hqE : encY h c q = .chain (3 + q.a) q.b := by simp [encY, hqx0, hqa]
          rw [hqE] at hle; simp [Mixed.Item.le] at hle; omega
        · have hqE : encY h c q = .chain (3 + q.b + h) (q.a - h) := by simp [encY, hqx0, hqa]
          rw [hqE] at hle; simp [Mixed.Item.le] at hle
          have hbc := hAq hqx1
          omega
      · -- q two-cherry, r one-cherry
        have hqy1' : q.y = 1 := by omega
        have hqred : enc4 h c q = .chain 7 (q.a + q.b - 2) := by simp [enc4, hqx0, hqy0]
        have hrred : enc4 h c r = encY h c r := by simp [enc4, encY, hrx0, hry0]
        rw [hqred, hrred] at hle
        by_cases hra : r.a < h
        · have hrE : encY h c r = .chain (3 + r.a) r.b := by simp [encY, hrx0, hra]
          rw [hrE] at hle; simp [Mixed.Item.le] at hle; omega
        · have hrE : encY h c r = .chain (3 + r.b + h) (r.a - h) := by simp [encY, hrx0, hra]
          rw [hrE] at hle; simp [Mixed.Item.le] at hle
          have hbc := hAr hrx1
          omega
      · -- both two-cherry
        have hqy1' : q.y = 1 := by omega
        have hry1' : r.y = 1 := by omega
        have hqred : enc4 h c q = .chain 7 (q.a + q.b - 2) := by simp [enc4, hqx0, hqy0]
        have hrred : enc4 h c r = .chain 7 (r.a + r.b - 2) := by simp [enc4, hrx0, hry0]
        rw [hqred, hrred] at hle
        simp only [Mixed.Item.le] at hle
        rcases hle with ⟨_, hlev⟩
        have hqs := hAq hqx1
        have hqB := hBq hqx1 hqy1'
        have hrs := hAr hrx1
        have hrB := hBr hrx1 hry1'
        have hposq1 : 0 < q.a := hvq.2.2.1 hqx1
        have hposq2 : 0 < q.b := hvq.2.2.2 hqy1'
        have hposr1 : 0 < r.a := hvr.2.2.1 hrx1
        have hposr2 : 0 < r.b := hvr.2.2.2 hry1'
        have hqbq : q.b ≤ q.a := hnq.2 (by omega)
        have hqbr : r.b ≤ r.a := hnr.2 (by omega)
        have hsum : q.a + q.b ≤ r.a + r.b := by omega
        have hcoord := y1_chain_le h c hpos hhc hne
          ⟨hposq2, hposq1, hposr2, hposr1⟩ hqbq hqbr
          (by tauto) (by tauto) (by tauto) (by tauto) hsum
        left
        exact ⟨hcoord.1, by omega, hcoord.2, by omega⟩

noncomputable def encReg (q : Terminal.Code) : Mixed.Item :=
  if q.x = 0 then .fork ⟨0, q.a, q.b⟩ else .chain (3 + q.a) q.b

theorem encReg_cost {q : Terminal.Code} (hv : q.valid) (hn : q.normal)
    (hy : q.x = 0 ∨ q.y = 0) : (encReg q).cost = q.cost := by
  have hxle := hv.1
  by_cases hx : q.x = 0
  · have hy0 : q.y = 0 := by have := hn.1; omega
    simp [encReg, hx, hy0, Mixed.Item.cost, ForkCode.cost, Terminal.Code.cost]
  · have hx1 : q.x = 1 := by omega
    have hy0 : q.y = 0 := by rcases hy with h | h; omega; exact h
    simp [encReg, hx, Mixed.Item.cost, Terminal.Code.cost, hx1, hy0]; omega

theorem encReg_allowed {q : Terminal.Code} (hv : q.valid) (hn : q.normal)
    (hy : q.x = 0 ∨ q.y = 0) (hxa : q.x = 1 → q.a < 4) :
    (encReg q).Allowed [0] (initial [0] [4, 5, 6]) := by
  have hxle := hv.1
  by_cases hx : q.x = 0
  · have hy0 : q.y = 0 := by have := hn.1; omega
    have hba : q.b ≤ q.a := by have := hn.2 (by omega); exact this
    rw [show encReg q = .fork ⟨0, q.a, q.b⟩ from by simp [encReg, hx]]
    exact fork_allowed_zero [4,5,6] q.a q.b hba
  · have hx1 : q.x = 1 := by omega
    have hlt : q.a < 4 := hxa hx1
    have hapos : 1 ≤ q.a := by have := hv.2.2.1 hx1; omega
    have hd : 3 + q.a ∈ ([4,5,6] : List Nat) := mem_456 (by omega) (by omega)
    rw [show encReg q = .chain (3 + q.a) q.b from by simp [encReg, hx]]
    exact chain_allowed_mem _ _ _ hd

theorem encReg_le {q r : Terminal.Code}
    (hvq : q.valid) (hnq : q.normal) (hvr : r.valid) (hnr : r.normal)
    (hyq : q.x = 0 ∨ q.y = 0) (hyr : r.x = 0 ∨ r.y = 0)
    (hle : (encReg q).le (encReg r)) : q.le r := by
  have hxle := hvq.1
  have hrxle := hvr.1
  by_cases hxq : q.x = 0
  · by_cases hxr : r.x = 0
    · have hq0 : q.y = 0 := by have := hnq.1; omega
      have hr0 : r.y = 0 := by have := hnr.1; omega
      have hqred : encReg q = .fork ⟨0, q.a, q.b⟩ := by simp [encReg, hxq]
      have hrred : encReg r = .fork ⟨0, r.a, r.b⟩ := by simp [encReg, hxr]
      rw [hqred, hrred] at hle
      simp only [Mixed.Item.le, ForkCode.le] at hle
      rcases hle with ⟨_, hqa, hqb⟩
      left; exact ⟨hqa, by omega, hqb, by omega⟩
    · have hxr1 : r.x = 1 := by omega
      have hqred : encReg q = .fork ⟨0, q.a, q.b⟩ := by simp [encReg, hxq]
      have hrred : encReg r = .chain (3 + r.a) r.b := by simp [encReg, hxr]
      rw [hqred, hrred] at hle; simp [Mixed.Item.le] at hle
  · have hxq1 : q.x = 1 := by omega
    by_cases hxr : r.x = 0
    · have hrred : encReg r = .fork ⟨0, r.a, r.b⟩ := by simp [encReg, hxr]
      have hqred : encReg q = .chain (3 + q.a) q.b := by simp [encReg, hxq]
      rw [hqred, hrred] at hle; simp [Mixed.Item.le] at hle
    · have hxr1 : r.x = 1 := by omega
      have hq0 : q.y = 0 := by rcases hyq with h | h; omega; exact h
      have hr0 : r.y = 0 := by rcases hyr with h | h; omega; exact h
      have hqred : encReg q = .chain (3 + q.a) q.b := by simp [encReg, hxq]
      have hrred : encReg r = .chain (3 + r.a) r.b := by simp [encReg, hxr]
      rw [hqred, hrred] at hle
      simp only [Mixed.Item.le] at hle
      rcases hle with ⟨heq, hlev⟩
      have haeq : q.a = r.a := by omega
      left; exact ⟨by omega, by omega, hlev, by omega⟩

def excCode6 (a b : Nat) : Fin 6 :=
  if a = 1 then ⟨0, by decide⟩
  else if a = 2 then (if b = 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩)
  else if b = 1 then ⟨3, by decide⟩
  else if b = 2 then ⟨4, by decide⟩ else ⟨5, by decide⟩

theorem excCode6_inj {a b A B : Nat}
    (hb : 1 ≤ b) (hba : b ≤ a) (ha : a ≤ 3)
    (hB : 1 ≤ B) (hBA : B ≤ A) (hA : A ≤ 3)
    (he : excCode6 a b = excCode6 A B) : a = A ∧ b = B := by
  have ha1 : 1 ≤ a := by omega
  have hA1 : 1 ≤ A := by omega
  interval_cases a <;> interval_cases A <;>
    interval_cases b <;> interval_cases B <;>
    simp [excCode6] at he ⊢ <;> omega

theorem cherry_h4c0_bound {m : Nat} (q : Fin m → Terminal.Code)
    (hv : ∀ i, (q i).valid) (hn : ∀ i, (q i).normal)
    (hc : ∀ i, (q i).cost ≤ 8 + i.val)
    (hbad : ∀ i j, i < j → ¬ (q i).le (q j))
    (hnot : ∀ i, ¬ (Terminal.pivot 4 0).le (q i)) :
    4 + m ≤ TargetBound := by
  classical
  let exc : Fin m → Prop := fun i => (q i).x = 1 ∧ (q i).y = 1
  let A : Finset (Fin m) := Finset.univ.filter (fun i => ¬ exc i)
  let E : Finset (Fin m) := Finset.univ.filter (fun i => exc i)
  have hsum : A.card + E.card = m := by
    have hd : Disjoint A E := Finset.disjoint_left.mpr (by
      intro i hi hj
      simp [A, E] at hi hj
      exact hi hj)
    have hu : A ∪ E = Finset.univ := by
      ext i
      simp only [A, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : exc i <;> simp [h]
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  have hE : E.card ≤ 6 := by
    let f : {i // i ∈ E} → Fin 6 := fun i =>
      excCode6 (q i.val).a (q i.val).b
    have hf : Function.Injective f := by
      intro i j hij
      apply Subtype.ext
      have hi : i.val ∈ E := i.property
      have hj : j.val ∈ E := j.property
      have hxi := (Finset.mem_filter.mp hi).2
      have hxj := (Finset.mem_filter.mp hj).2
      have hqi : (q i.val).x = 1 ∧ (q i.val).y = 1 := hxi
      have hqj : (q j.val).x = 1 ∧ (q j.val).y = 1 := hxj
      have hnoti := hnot i.val
      have hnotj := hnot j.val
      have halti : (q i.val).a < 4 ∧ (q i.val).b < 4 := by
        constructor
        · by_contra h
          apply hnoti
          left -- direct pivot le
          unfold Terminal.Code.direct Terminal.pivot
          simp only
          have h4 : 4 ≤ (q i.val).a := by omega
          have hx := hqi.1
          have hy := hqi.2
          omega
        · by_contra h
          apply hnoti
          right
          unfold Terminal.Code.direct Terminal.Code.flip Terminal.pivot
          simp only
          have hx := hqi.1
          have hy := hqi.2
          omega
      have haltj : (q j.val).a < 4 ∧ (q j.val).b < 4 := by
        constructor
        · by_contra h
          apply hnotj
          left
          unfold Terminal.Code.direct Terminal.pivot
          simp only
          have h4 : 4 ≤ (q j.val).a := by omega
          have hx := hqj.1
          have hy := hqj.2
          omega
        · by_contra h
          apply hnotj
          right
          unfold Terminal.Code.direct Terminal.Code.flip Terminal.pivot
          simp only
          have hx := hqj.1
          have hy := hqj.2
          omega
      have hb_i : 0 < (q i.val).b := (hv i.val).2.2.2 hqi.2
      have hb_j : 0 < (q j.val).b := (hv j.val).2.2.2 hqj.2
      have hba_i : (q i.val).b ≤ (q i.val).a := (hn i.val).2 (by omega)
      have hba_j : (q j.val).b ≤ (q j.val).a := (hn j.val).2 (by omega)
      have heq := excCode6_inj (by omega : 1 ≤ (q i.val).b) hba_i (by omega)
        (by omega : 1 ≤ (q j.val).b) hba_j (by omega) hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hbad i.val j.val hlt (Or.inl
          ⟨by omega, by omega, by omega, by omega⟩)
      · exact hbad j.val i.val hgt (Or.inl
          ⟨by omega, by omega, by omega, by omega⟩)
    have hcard := Fintype.card_le_of_injective f hf
    simpa only [Fintype.card_coe, Fintype.card_fin] using hcard
  let g : Fin A.card → Fin m := fun k => ((A.orderIsoOfFin rfl) k).val
  have hgm : StrictMono g := fun i j hij => (A.orderIsoOfFin rfl).strictMono hij
  have hgval : ∀ k, (g k).val ≤ k.val + (m - A.card) := by
    intro k
    have hh := strictMono_val_bound g hgm k
    omega
  have hgmem : ∀ k, ¬ exc (g k) := by
    intro k
    have hmem := (A.orderIsoOfFin rfl k).property
    exact (Finset.mem_filter.mp hmem).2
  let p : Fin A.card → Mixed.Item := fun k => encReg (q (g k))
  let ps := List.ofFn p
  have hfit : Mixed.Fits 14 ps := by
    apply Mixed.fits_ofFn
    intro k
    have hcostk := encReg_cost (hv (g k)) (hn (g k)) (by
      have hne := hgmem k
      change ¬ ((q (g k)).x = 1 ∧ (q (g k)).y = 1) at hne
      by_cases hx : (q (g k)).x = 0
      · exact Or.inl hx
      · right
        have hx1 : (q (g k)).x = 1 := by have := (hv (g k)).1; omega
        by_contra hy
        have hy1 : (q (g k)).y = 1 := by have := (hv (g k)).2.1; omega
        exact hne ⟨hx1, hy1⟩)
    rw [hcostk]
    have hcg := hc (g k)
    have hgv := hgval k
    omega
  have hbadp : Mixed.Bad ps := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    have hlt : g i < g j := hgm hij
    have hvalidi := hv (g i)
    have hvalidj := hv (g j)
    have hnormi := hn (g i)
    have hnormj := hn (g j)
    have hyg : ∀ k : Fin A.card, (q (g k)).x = 0 ∨ (q (g k)).y = 0 := by
      intro k
      have hne := hgmem k
      change ¬ ((q (g k)).x = 1 ∧ (q (g k)).y = 1) at hne
      by_cases hx : (q (g k)).x = 0
      · exact Or.inl hx
      · right
        have hx1 : (q (g k)).x = 1 := by have := (hv (g k)).1; omega
        by_contra hy
        have hy1 : (q (g k)).y = 1 := by have := (hv (g k)).2.1; omega
        exact hne ⟨hx1, hy1⟩
    have hle' : (q (g i)).le (q (g j)) := encReg_le hvalidi hnormi hvalidj hnormj
      (hyg i) (hyg j) hle
    exact hbad (g i) (g j) hlt hle'
  have hall : ∀ x ∈ ps, x.Allowed [0] (initial [0] [4,5,6]) := by
    change ∀ x ∈ List.ofFn p, x.Allowed [0] (initial [0] [4,5,6])
    rw [List.forall_mem_ofFn_iff]
    intro k
    apply encReg_allowed (hv (g k)) (hn (g k))
    · have hne := hgmem k
      change ¬ ((q (g k)).x = 1 ∧ (q (g k)).y = 1) at hne
      by_cases hx : (q (g k)).x = 0
      · exact Or.inl hx
      · right
        have hx1 : (q (g k)).x = 1 := by have := (hv (g k)).1; omega
        by_contra hy
        have hy1 : (q (g k)).y = 1 := by have := (hv (g k)).2.1; omega
        exact hne ⟨hx1, hy1⟩
    · intro hx1
      have hnotg := hnot (g k)
      by_contra hge
      apply hnotg
      left
      unfold Terminal.Code.direct Terminal.pivot
      simp only
      have hxb := hv (g k)
      have hyb := hn (g k)
      have hxb1 := hxb.1
      have hyb1 := hxb.2.1
      have hy0 : (q (g k)).y = 0 := by
        have hne := hgmem k
        change ¬ ((q (g k)).x = 1 ∧ (q (g k)).y = 1) at hne
        by_contra hy
        have hy1 : (q (g k)).y = 1 := by omega
        exact hne ⟨hx1, hy1⟩
      have h4 : 4 ≤ (q (g k)).a := by omega
      omega
  have hlen : ps.length = A.card := by simp [ps]
  have hbnd := Mixed.certificate_bound [0] [4,5,6] 14 52776558133244 row_III_4b
    row_III_4b_closed row_III_4b_initial ps hfit hbadp hall
  rw [hlen] at hbnd
  have hm : m = A.card + E.card := by omega
  unfold TargetBound
  omega

theorem pivot_not_le_A {h c : Nat} {q : Terminal.Code}
    (hnot : ¬ (Terminal.pivot h c).le q) (hx : q.x = 1) :
    q.a < h ∨ q.b < c := by
  by_contra hh
  push_neg at hh
  apply hnot
  left
  unfold Terminal.Code.direct Terminal.pivot
  simp only
  exact ⟨hh.1, by omega, hh.2, by omega⟩

theorem pivot_not_le_B {h c : Nat} {q : Terminal.Code}
    (hnot : ¬ (Terminal.pivot h c).le q) (hx : q.x = 1) (hy : q.y = 1) :
    q.b < h ∨ q.a < c := by
  by_contra hh
  push_neg at hh
  apply hnot
  right
  unfold Terminal.Code.direct Terminal.Code.flip Terminal.pivot
  simp only
  exact ⟨hh.1, by omega, hh.2, by omega⟩

theorem branch_of_A {h c : Nat} {q : Terminal.Code}
    (hA : q.a < h ∨ q.b < c) (hle : h ≤ q.a) : q.b < c := by
  rcases hA with h | h
  · omega
  · exact h

theorem cherry4_tail_bound {h c m : Nat} (hpos : 1 ≤ h) (hhc : h + c ≤ 4)
    (hne : ¬ (h = 4 ∧ c = 0))
    (q : Fin m → Terminal.Code)
    (hv : ∀ i, (q i).valid) (hn : ∀ i, (q i).normal)
    (hcost : ∀ i, (q i).cost ≤ 8 + i.val)
    (hnot : ∀ i, ¬ (Terminal.pivot h c).le (q i))
    (hbad : ∀ i j, i < j → ¬ (q i).le (q j)) :
    4 + m ≤ TargetBound := by
  classical
  have hA : ∀ i, (q i).x = 1 → ((q i).a < h ∨ (q i).b < c) :=
    fun i => pivot_not_le_A (hnot i)
  have hB : ∀ i, (q i).x = 1 → (q i).y = 1 → ((q i).b < h ∨ (q i).a < c) :=
    fun i => pivot_not_le_B (hnot i)
  let enc : Fin m → Mixed.Item := fun i => enc4 h c (q i)
  let ps := List.ofFn enc
  have hfit : Mixed.Fits 9 ps := by
    apply Mixed.fits_ofFn
    intro i
    have hc := enc4_cost (h := h) (c := c) (hv i) (hn i)
    change (enc4 h c (q i)).cost ≤ 9 + i.val
    rw [hc]
    have := hcost i
    omega
  have hbadp : Mixed.Bad ps := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    exact hbad i j hij (enc4_le hpos hhc hne (hv i) (hn i) (hv j) (hn j)
      (hA i) (hA j) (hB i) (hB j) hle)
  have hall : ∀ x ∈ ps, x.Allowed [0] (initial [0] [4,5,6,7]) := by
    change ∀ x ∈ List.ofFn enc, x.Allowed [0] (initial [0] [4,5,6,7])
    rw [List.forall_mem_ofFn_iff]
    intro i
    apply enc4_allowed (hv i) (hn i) hpos (by omega)
    intro hx1 hle
    rcases hA i hx1 with h | h
    · omega
    · exact h
  have hlen : ps.length = m := by simp [ps]
  have hb := Mixed.certificate_bound [0] [4,5,6,7] 9 70368744177660 row_III_4a
    row_III_4a_closed row_III_4a_initial ps hfit hbadp hall
  rw [hlen] at hb
  unfold TargetBound
  omega

theorem cherry5_y0_tail_bound {h c m : Nat} (hpos : 1 ≤ h) (hhc : h + c ≤ 5)
    (q : Fin m → Terminal.Code)
    (hv : ∀ i, (q i).valid) (hn : ∀ i, (q i).normal)
    (hy0 : ∀ i, (q i).y = 0)
    (hcost : ∀ i, (q i).cost ≤ 9 + i.val)
    (hnot : ∀ i, ¬ (Terminal.pivot h c).le (q i))
    (hbad : ∀ i j, i < j → ¬ (q i).le (q j)) :
    5 + m ≤ TargetBound := by
  classical
  have hA : ∀ i, (q i).x = 1 → ((q i).a < h ∨ (q i).b < c) :=
    fun i => pivot_not_le_A (hnot i)
  let enc : Fin m → Mixed.Item := fun i => encY h c (q i)
  let ps := List.ofFn enc
  have hfit : Mixed.Fits 9 ps := by
    apply Mixed.fits_ofFn
    intro i
    have hc := encY_cost (h := h) (c := c) (hv i) (hn i) (Or.inr (hy0 i))
    change (encY h c (q i)).cost ≤ 9 + i.val
    rw [hc]
    exact hcost i
  have hbadp : Mixed.Bad ps := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    apply hbad i j hij
    apply encY_le hpos hhc (hv i) (hn i) (hv j) (hn j)
      (Or.inr (hy0 i)) (Or.inr (hy0 j))
    · intro hx1 hle'
      exact branch_of_A (hA i hx1) hle'
    · intro hx1 hle'
      exact branch_of_A (hA j hx1) hle'
    · exact hle
  have hall : ∀ x ∈ ps, x.Allowed [0] (initial [0] [4,5,6,7]) := by
    change ∀ x ∈ List.ofFn enc, x.Allowed [0] (initial [0] [4,5,6,7])
    rw [List.forall_mem_ofFn_iff]
    intro i
    apply encY_allowed (hv i) (hn i) (Or.inr (hy0 i)) hpos hhc
    intro hx1 hle'
    exact branch_of_A (hA i hx1) hle'
  have hlen : ps.length = m := by simp [ps]
  have hb := Mixed.certificate_bound [0] [4,5,6,7] 9 70368744177660 row_III_4a
    row_III_4a_closed row_III_4a_initial ps hfit hbadp hall
  rw [hlen] at hb
  unfold TargetBound
  omega

theorem pivot_eq_of_flags {q : Terminal.Code} (hx : q.x = 1) (hy : q.y = 0) :
    Terminal.pivot q.a q.b = q := by
  unfold Terminal.pivot
  cases q with
  | mk a x b y => simp_all

theorem terminal_controlled7_normal_bound {n : Nat} (p : Fin n → Terminal.Code)
    (hv : ∀ i, (p i).valid) (hn : ∀ i, (p i).normal)
    (hc : ∀ i, (p i).cost ≤ 7 + i.val)
    (hbad : ∀ i j, i < j → ¬ (p i).le (p j)) :
    3 + n ≤ TargetBound := by
  classical
  by_cases hn0 : n = 0
  · subst n
    unfold TargetBound
    omega
  by_cases hn1 : n = 1
  · subst n
    unfold TargetBound
    omega
  have hn2 : 2 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let p0 := p i0
  have hv0 : p0.valid := hv i0
  have hn0' : p0.normal := hn i0
  have hc0 : p0.cost ≤ 7 := by
    have := hc i0
    simpa [i0] using this
  have hxle0 := hv0.1
  have hyle0 := hv0.2.1
  by_cases hx0 : p0.x = 0
  · -- plain first code
    have hy0 : p0.y = 0 := by have := hn0'.1; omega
    have hS : p0.a + p0.b ≤ 6 := by
      unfold Terminal.Code.cost at hc0; omega
    let idx : Fin (n - 1) → Fin n := fun k =>
      ⟨k.val + 1, by have := k.isLt; omega⟩
    let q : Fin (n - 1) → Terminal.Code := fun k => p (idx k)
    have hqv : ∀ k, (q k).valid := fun k => hv (idx k)
    have hqn : ∀ k, (q k).normal := fun k => hn (idx k)
    have hqbad : ∀ i j, i < j → ¬ (q i).le (q j) := by
      intro i j hij
      exact hbad (idx i) (idx j) (by
        apply Fin.lt_def.mpr
        change i.val + 1 < j.val + 1
        have := Fin.lt_def.mp hij
        omega)
    have hqc : ∀ k, (q k).cost ≤ 8 + k.val := by
      intro k
      have h := hc (idx k)
      change (p (idx k)).cost ≤ 8 + k.val
      have hval : (idx k).val = k.val + 1 := rfl
      omega
    have hs : ∀ k, (q k).a < p0.a ∨ (q k).b < p0.b := by
      intro k
      have hlt : i0 < idx k := by
        apply Fin.lt_def.mpr
        change 0 < k.val + 1
        omega
      have hnle := hbad i0 (idx k) hlt
      by_contra hh
      push_neg at hh
      apply hnle
      left
      unfold Terminal.Code.direct
      exact ⟨hh.1, by rw [hx0]; exact Nat.zero_le _, hh.2, by rw [hy0]; exact Nat.zero_le _⟩
    have hpt := plain_tail_colored p0.a p0.b 8 (n - 1) (by omega) q hqv hqc hs hqbad
    have hpow : 2 ^ (4 * (p0.a + p0.b)) ≤ 2 ^ 24 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hmul : (4 * (p0.a + p0.b) + 8) * 2 ^ (4 * (p0.a + p0.b)) ≤
        32 * 2 ^ 24 := by
      have h1 : 4 * (p0.a + p0.b) + 8 ≤ 32 := by omega
      exact Nat.mul_le_mul h1 hpow
    have hnum : 32 * (2 : Nat) ^ 24 ≤ 844424930131960 := by norm_num
    unfold TargetBound
    omega
  · have hx1 : p0.x = 1 := by omega
    by_cases hy0 : p0.y = 0
    · -- one-cherry first code
      have hpos : 1 ≤ p0.a := by have := hv0.2.2.1 hx1; omega
      have hsum : p0.a + p0.b ≤ 4 := by
        unfold Terminal.Code.cost at hc0; omega
      let idx : Fin (n - 1) → Fin n := fun k =>
        ⟨k.val + 1, by have := k.isLt; omega⟩
      let q : Fin (n - 1) → Terminal.Code := fun k => p (idx k)
      have hqv : ∀ k, (q k).valid := fun k => hv (idx k)
      have hqn : ∀ k, (q k).normal := fun k => hn (idx k)
      have hqc : ∀ k, (q k).cost ≤ 8 + k.val := by
        intro k
        have h := hc (idx k)
        change (p (idx k)).cost ≤ 8 + k.val
        have hval : (idx k).val = k.val + 1 := rfl
        omega
      have hqbad : ∀ i j, i < j → ¬ (q i).le (q j) := by
        intro i j hij
        exact hbad (idx i) (idx j) (by
          apply Fin.lt_def.mpr
          change i.val + 1 < j.val + 1
          have := Fin.lt_def.mp hij
          omega)
      have hpiv : Terminal.pivot p0.a p0.b = p0 := pivot_eq_of_flags hx1 hy0
      have hnot : ∀ k, ¬ (Terminal.pivot p0.a p0.b).le (q k) := by
        intro k
        rw [hpiv]
        have hlt : i0 < idx k := by
          apply Fin.lt_def.mpr
          change 0 < k.val + 1
          omega
        exact hbad i0 (idx k) hlt
      by_cases hspec : p0.a = 4 ∧ p0.b = 0
      · have hnot4 : ∀ k, ¬ (Terminal.pivot 4 0).le (q k) := by
          intro k
          have hpiv4 : Terminal.pivot p0.a p0.b = Terminal.pivot 4 0 := by
            unfold Terminal.pivot
            rw [hspec.1, hspec.2]
          rw [← hpiv4]
          exact hnot k
        have hh := cherry_h4c0_bound q hqv hqn hqc hqbad hnot4
        omega
      · have hh := cherry4_tail_bound (h := p0.a) (c := p0.b) hpos hsum hspec q
          hqv hqn hqc hnot hqbad
        omega
    · -- two-cherry first code
      have hy1 : p0.y = 1 := by omega
      have hpa_pos : 0 < p0.a := by have := hv0.2.2.1 hx1; omega
      have hpb_pos : 0 < p0.b := by have := hv0.2.2.2 hy1; omega
      have hpba : p0.b ≤ p0.a := hn0'.2 (by omega)
      have hsum2 : p0.a + p0.b ≤ 2 := by
        unfold Terminal.Code.cost at hc0; omega
      have hpa1 : p0.a = 1 := by omega
      have hpb1 : p0.b = 1 := by omega
      let idx : Fin (n - 1) → Fin n := fun k =>
        ⟨k.val + 1, by have := k.isLt; omega⟩
      let q : Fin (n - 1) → Terminal.Code := fun k => p (idx k)
      have hqv : ∀ k, (q k).valid := fun k => hv (idx k)
      have hqn : ∀ k, (q k).normal := fun k => hn (idx k)
      have hqbad : ∀ i j, i < j → ¬ (q i).le (q j) := by
        intro i j hij
        exact hbad (idx i) (idx j) (by
          apply Fin.lt_def.mpr
          change i.val + 1 < j.val + 1
          have := Fin.lt_def.mp hij
          omega)
      have hqc : ∀ k, (q k).cost ≤ 8 + k.val := by
        intro k
        have h := hc (idx k)
        change (p (idx k)).cost ≤ 8 + k.val
        have hval : (idx k).val = k.val + 1 := rfl
        omega
      have hqy0 : ∀ k, (q k).y = 0 := by
        intro k
        by_contra hy
        have hqyle := (hqv k).2.1
        have hqy1 : (q k).y = 1 := by omega
        have hqxle := (hqv k).1
        have hqnorm := hqn k
        have hqylex := hqnorm.1
        have hqx1 : (q k).x = 1 := by omega
        have hqa_pos : 0 < (q k).a := (hqv k).2.2.1 hqx1
        have hqb_pos : 0 < (q k).b := (hqv k).2.2.2 hqy1
        have hlt : i0 < idx k := by
          apply Fin.lt_def.mpr
          change 0 < k.val + 1
          omega
        apply hbad i0 (idx k) hlt
        left
        have hp0a : (p i0).a = 1 := hpa1
        have hp0b : (p i0).b = 1 := hpb1
        have hp0x : (p i0).x = 1 := hx1
        have hp0y : (p i0).y = 1 := hy1
        have hqka : 0 < (p (idx k)).a := hqa_pos
        have hqkb : 0 < (p (idx k)).b := hqb_pos
        have hqkx : (p (idx k)).x = 1 := hqx1
        have hqky : (p (idx k)).y = 1 := hqy1
        unfold Terminal.Code.direct
        exact ⟨by omega, by omega, by omega, by omega⟩
      have hq0_pos : 0 < n - 1 := by omega
      let j0 : Fin (n - 1) := ⟨0, hq0_pos⟩
      let q0 := q j0
      have hq0v : q0.valid := hqv j0
      have hq0n : q0.normal := hqn j0
      have hq0c : q0.cost ≤ 8 := by
        have := hqc j0
        simpa [j0] using this
      have hq0y0 : q0.y = 0 := hqy0 j0
      have hq0xle := hq0v.1
      let m := n - 2
      let jdx : Fin m → Fin (n - 1) := fun k =>
        ⟨k.val + 1, by have := k.isLt; dsimp [m] at this; omega⟩
      let r : Fin m → Terminal.Code := fun k => q (jdx k)
      have hrv : ∀ k, (r k).valid := fun k => hqv (jdx k)
      have hrn : ∀ k, (r k).normal := fun k => hqn (jdx k)
      have hry0 : ∀ k, (r k).y = 0 := fun k => hqy0 (jdx k)
      have hrc : ∀ k, (r k).cost ≤ 9 + k.val := by
        intro k
        have h := hqc (jdx k)
        change (q (jdx k)).cost ≤ 9 + k.val
        have hval : (jdx k).val = k.val + 1 := rfl
        omega
      have hrbad : ∀ i j, i < j → ¬ (r i).le (r j) := by
        intro i j hij
        exact hqbad (jdx i) (jdx j) (by
          apply Fin.lt_def.mpr
          change i.val + 1 < j.val + 1
          have := Fin.lt_def.mp hij
          omega)
      by_cases hq0x0 : q0.x = 0
      · have hq0y0' : q0.y = 0 := by have := hq0n.1; omega
        have hS : q0.a + q0.b ≤ 7 := by
          have hc0' := hq0c
          unfold Terminal.Code.cost at hc0'
          omega
        have hs : ∀ k, (r k).a < q0.a ∨ (r k).b < q0.b := by
          intro k
          have hlt : j0 < jdx k := by
            apply Fin.lt_def.mpr
            dsimp [j0, jdx]
            change 0 < k.val + 1
            omega
          have hnle := hqbad j0 (jdx k) hlt
          by_contra hh
          push_neg at hh
          apply hnle
          left
          unfold Terminal.Code.direct
          exact ⟨hh.1, by rw [hq0x0]; exact Nat.zero_le _, hh.2, by rw [hq0y0']; exact Nat.zero_le _⟩
        have hpt := plain_tail_colored q0.a q0.b 9 m (by omega) r hrv hrc hs hrbad
        have hpow : 2 ^ (4 * (q0.a + q0.b)) ≤ 2 ^ 28 :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hmul : (4 * (q0.a + q0.b) + 9) * 2 ^ (4 * (q0.a + q0.b)) ≤
            37 * 2 ^ 28 := by
          have h1 : 4 * (q0.a + q0.b) + 9 ≤ 37 := by omega
          exact Nat.mul_le_mul h1 hpow
        have hnum : 37 * (2 : Nat) ^ 28 ≤ 844424930131960 := by norm_num
        unfold TargetBound
        omega
      · have hq0x1 : q0.x = 1 := by omega
        have hpos : 1 ≤ q0.a := by have := hq0v.2.2.1 hq0x1; omega
        have hsum5 : q0.a + q0.b ≤ 5 := by
          have hc0' := hq0c
          unfold Terminal.Code.cost at hc0'
          omega
        have hq0piv : Terminal.pivot q0.a q0.b = q0 := pivot_eq_of_flags hq0x1 hq0y0
        have hnot : ∀ k, ¬ (Terminal.pivot q0.a q0.b).le (r k) := by
          intro k
          rw [hq0piv]
          have hlt : j0 < jdx k := by
            apply Fin.lt_def.mpr
            dsimp [j0, jdx]
            change 0 < k.val + 1
            omega
          exact hqbad j0 (jdx k) hlt
        have hh := cherry5_y0_tail_bound (h := q0.a) (c := q0.b) hpos hsum5 r
          hrv hrn hry0 hrc hnot hrbad
        omega

end Thin122
end WeakTree3
