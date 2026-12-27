import Tree3TerminalSplit

/-! Arithmetic interface for terminal-cherry trees. Both limbs can be
exchanged. A flag is the number of leaves in each terminal arm. -/
set_option maxHeartbeats 5000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3
namespace RootedTree.RootSplit
variable {T : RootedTree}

def flip (D : RootSplit T) : RootSplit T where
  A := D.B
  B := D.A
  cover := by
    intro u
    rcases D.cover u with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  nonrootA := D.nonrootB
  nonrootB := D.nonrootA
  cross := fun u hu v hv => incomp_symm (D.cross v hv u hu)

end RootedTree.RootSplit

namespace Terminal
structure Code where
  a : Nat
  x : Nat
  b : Nat
  y : Nat
  deriving DecidableEq, Repr

namespace Code
def cost (p : Code) : Nat := 1+p.a+p.b+2*p.x+2*p.y
def valid (p : Code) : Prop :=
  p.x ≤ 1 ∧ p.y ≤ 1 ∧ (p.x = 1 → 0 < p.a) ∧ (p.y = 1 → 0 < p.b)
def direct (p q : Code) : Prop :=
  p.a ≤ q.a ∧ p.x ≤ q.x ∧ p.b ≤ q.b ∧ p.y ≤ q.y
def flip (p : Code) : Code := ⟨p.b,p.y,p.a,p.x⟩
def le (p q : Code) : Prop := direct p q ∨ direct p q.flip
end Code

def Represents (T : RootedTree) (p : Code) : Prop :=
  p.valid ∧ ∃ D : RootedTree.RootSplit T,
    D.A.H.card = p.a ∧ D.A.L.card = p.x ∧ D.A.R.card = p.x ∧
    D.B.H.card = p.b ∧ D.B.L.card = p.y ∧ D.B.R.card = p.y

theorem cost_eq {T : RootedTree} {p : Code} (hp : Represents T p) :
    p.cost = T.n := by
  obtain ⟨_,D,ha,hx,hx',hb,hy,hy'⟩ := hp
  have hh := D.size_eq
  unfold Code.cost
  omega

theorem classify (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 1 2 1).tree T) :
    ∃ p, Represents T p := by
  obtain ⟨D,ha,hx,hb,hy⟩ := T.terminal_root_split hs hf
  exact ⟨⟨D.A.H.card,D.A.L.card,D.B.H.card,D.B.L.card⟩,
    ⟨hx,hy,(by
      intro he
      change D.A.L.card = 1 at he
      have hn := Finset.card_pos.mp (show 0 < D.A.L.card by omega)
      obtain ⟨u,hu⟩ := D.A.supportL hn
      exact Finset.card_pos.mpr ⟨u,hu⟩), (by
      intro he
      change D.B.L.card = 1 at he
      have hn := Finset.card_pos.mp (show 0 < D.B.L.card by omega)
      obtain ⟨u,hu⟩ := D.B.supportL hn
      exact Finset.card_pos.mpr ⟨u,hu⟩)⟩,
    D,rfl,rfl,ha.symm,rfl,rfl,hb.symm⟩

theorem embeds_direct {S T : RootedTree} {p q : Code}
    (hp : Represents S p) (hq : Represents T q) (h : p.direct q) :
    Embeds S T := by
  obtain ⟨_,D,da,dx,dx',db,dy,dy'⟩ := hp
  obtain ⟨_,E,ea,ex,ex',eb,ey,ey'⟩ := hq
  exact D.embeds_of_counts E (by have := h.1; omega)
    (by have := h.2.1; omega) (by have := h.2.1; omega)
    (by have := h.2.2.1; omega) (by have := h.2.2.2; omega)
    (by have := h.2.2.2; omega)

theorem represents_flip {T : RootedTree} {p : Code} (hp : Represents T p) :
    Represents T p.flip := by
  obtain ⟨hv,D,ha,hx,hx',hb,hy,hy'⟩ := hp
  exact ⟨⟨hv.2.1,hv.1,hv.2.2.2,hv.2.2.1⟩,D.flip,hb,hy,hy',ha,hx,hx'⟩

theorem embeds {S T : RootedTree} {p q : Code}
    (hp : Represents S p) (hq : Represents T q) (h : p.le q) :
    Embeds S T := by
  rcases h with h|h
  · exact embeds_direct hp hq h
  · exact embeds_direct hp (represents_flip hq) h

def Controlled {n : Nat} (t : Nat) (p : Fin n → Code) : Prop :=
  (∀ i, (p i).valid ∧ (p i).cost ≤ t+i.val) ∧
  (∀ i j, i < j → ¬ (p i).le (p j))

-- When the first tree has two plain limbs, every later code lies
-- in one of finitely many chains. The tag records which coordinate is
-- bounded and the two terminal flags.
def stripTag (a : Nat) (q : Code) : Nat :=
  4*(if q.a < a then q.a else a+q.b) + 2*q.x+q.y

def stripLevel (a : Nat) (q : Code) : Nat :=
  if q.a < a then q.b else q.a

theorem strip_tag_lt (a b : Nat) (q : Code) (hv : q.valid)
    (hs : q.a < a ∨ q.b < b) : stripTag a q < 4*(a+b) := by
  unfold stripTag
  have hx := hv.1
  have hy := hv.2.1
  split_ifs <;> omega

theorem strip_compare (a : Nat) (q r : Code)
    (hq : q.valid) (hr : r.valid)
    (he : stripTag a q = stripTag a r)
    (hl : stripLevel a q ≤ stripLevel a r) : q.direct r := by
  have hqx := hq.1
  have hqy := hq.2.1
  have hrx := hr.1
  have hry := hr.2.1
  unfold stripTag at he
  unfold stripLevel at hl
  unfold Code.direct
  split_ifs at he hl <;> omega

theorem plain_tail_bound {n : Nat} (a b : Nat) (hab : a+b ≤ 5)
    (p : Fin n → Code)
    (hv : ∀ i, (p i).valid)
    (hc : ∀ i, (p i).cost ≤ 7+i.val)
    (hs : ∀ i, (p i).a < a ∨ (p i).b < b)
    (hb : ∀ i j, i < j → ¬ (p i).le (p j)) :
    3+n ≤ TargetBound := by
  let tag : Fin n → Nat := fun i => stripTag a (p i)
  let level : Fin n → Nat := fun i => stripLevel a (p i)
  have ht (i) : tag i < 4*(a+b) := strip_tag_lt a b (p i) (hv i) (hs i)
  have hl (i) : level i ≤ (p i).cost := by
    unfold level stripLevel Code.cost
    split_ifs <;> omega
  have hh := colored_desc_bound (t := 10+4*(a+b)) (K := 4*(a+b))
    tag level ht (by
      intro i
      have h1 := ht i
      have h2 := hl i
      have h3 := hc i
      omega) (by
      intro i j hij he
      by_contra hn
      have hle : level i ≤ level j := Nat.le_of_not_gt hn
      have he' := strip_compare a (p i) (p j) (hv i) (hv j) he
        (by simpa [level] using hle)
      exact hb i j hij (Or.inl he'))
  have hnum : (10+4*(a+b)+1)*2^(4*(a+b)) ≤ TargetBound := by
    unfold TargetBound
    have h1 : 4*(a+b) ≤ 20 := by omega
    have h2 : 2^(4*(a+b)) ≤ (2:Nat)^20 := Nat.pow_le_pow_right (by decide) h1
    have h3 : 10+4*(a+b)+1 ≤ 31 := by omega
    exact le_trans (Nat.mul_le_mul h3 h2) (by norm_num)
  omega

theorem plain_first_bound {n : Nat} (p : Fin (n+1) → Code)
    (hp : Controlled 6 p) (ha : (p 0).x = 0) (hb : (p 0).y = 0) :
    2+(n+1) ≤ TargetBound := by
  have hab : (p 0).a + (p 0).b ≤ 5 := by
    have hh := (hp.1 0).2
    unfold Code.cost at hh
    change 1+(p 0).a+(p 0).b+2*(p 0).x+2*(p 0).y ≤ 6+0 at hh
    omega
  let q : Fin n → Code := fun i => p i.succ
  have hs (i : Fin n) : (q i).a < (p 0).a ∨ (q i).b < (p 0).b := by
    have hn := hp.2 0 i.succ (by change 0 < i.val+1; omega)
    by_contra hh
    have h1 : ¬ (q i).a < (p 0).a := fun h => hh (Or.inl h)
    have h2 : ¬ (q i).b < (p 0).b := fun h => hh (Or.inr h)
    apply hn
    have haa : (p 0).a ≤ (q i).a := Nat.le_of_not_gt h1
    have hba : (p 0).b ≤ (q i).b := Nat.le_of_not_gt h2
    have hxa : (p 0).x ≤ (q i).x := by rw [ha]; exact Nat.zero_le _
    have hya : (p 0).y ≤ (q i).y := by rw [hb]; exact Nat.zero_le _
    left
    unfold Code.direct
    exact ⟨haa,hxa,hba,hya⟩
  have hh := plain_tail_bound _ _ hab q
    (fun i => (hp.1 i.succ).1) (by
      intro i
      have h := (hp.1 i.succ).2
      change (q i).cost ≤ 6+(i.val+1) at h
      omega) hs (by
      intro i j hij
      exact hp.2 i.succ j.succ (by simpa using hij))
  omega

-- This is the remaining purely arithmetic statement for this opening.
def ArithmeticBound : Prop :=
  ∀ (n : Nat) (p : Fin n → Code), Controlled 6 p → 2+n ≤ TargetBound

def CherryFirstBound : Prop :=
  ∀ (n : Nat) (p : Fin (n+1) → Code), Controlled 6 p →
    0 < (p 0).x + (p 0).y → 2+(n+1) ≤ TargetBound

theorem arithmetic_of_cherry (h : CherryFirstBound) : ArithmeticBound := by
  intro n p hp
  cases n with
  | zero => unfold TargetBound; omega
  | succ n =>
    by_cases hc : 0 < (p 0).x + (p 0).y
    · exact h n p hp hc
    · exact plain_first_bound p hp (by omega) (by omega)

end Terminal

theorem starPairBound_f121_of_terminal
    (h : Terminal.ArithmeticBound) : StarPairBound (.fork 1 2 1) := by
  intro len seq hb hl h0 h1
  let f : Fin (len-2) → Fin len := fun i => ⟨i.val+2,by have := i.isLt; omega⟩
  let tail : Fin (len-2) → RootedTree := seq ∘ f
  have hs (i : Fin (len-2)) : ¬ Embeds Shape.star3.tree (tail i) := by
    intro hi
    apply hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+2; omega)
    simpa only [tail, Function.comp_apply, h0] using hi
  have hf (i : Fin (len-2)) : ¬ Embeds (Shape.fork 1 2 1).tree (tail i) := by
    intro hi
    apply hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+2; omega)
    simpa only [tail, Function.comp_apply, h1] using hi
  have hex (i : Fin (len-2)) : ∃ p, Terminal.Represents (tail i) p :=
    Terminal.classify _ (hs i) (hf i)
  choose p hp using hex
  have hc : Terminal.Controlled 6 p := by
    constructor
    · intro i
      refine ⟨(hp i).1,?_⟩
      have he := Terminal.cost_eq (hp i)
      have hh := hb.1 (f i)
      change (tail i).n ≤ i.val+2+4 at hh
      omega
    · intro i j hij he
      exact hb.2 (f i) (f j) (by
        change i.val+2 < j.val+2
        have hh : i.val < j.val := hij
        omega) (Terminal.embeds (hp i) (hp j) he)
  have hh := h (len-2) p hc
  omega

end WeakTree3
