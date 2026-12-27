import Tree3WordTools
import Tree3BoundTools
import Tree3PairBound

/-! Word-language bounds for the F(0,2,2) tail. -/
set_option maxHeartbeats 20000000
open scoped BigOperators
namespace WeakTree3
namespace RootedTree

theorem word_bit_mem (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T)
    {x : Nat} (hx : x ∈ T.word) : x = 0 ∨ x = 1 := by
  rw [word] at hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact T.wordBit_zero_or_one hs i

theorem word_cost_le_pred (T : RootedTree) (hs : ¬ Embeds Shape.star3.tree T) :
    T.word.length + T.word.count 1 ≤ T.n - 1 := by
  by_cases hn : 2 ≤ T.n
  · exact T.word_cost_le hs hn
  · have hcard : T.spine.card = 0 := by
      by_contra hne
      have hpos : 0 < T.spine.card := Nat.pos_of_ne_zero hne
      have := two_le_n_of_spine_pos T hpos
      omega
    have hlen : T.word.length = 0 := by
      rw [word_length_eq]; exact hcard
    have hcount : T.word.count 1 = 0 := by
      rw [word_count_one]
      unfold wordOnes
      have : (Finset.univ.filter (fun i : Fin T.spine.card => T.wordBit i = 1)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i _
        have := i.isLt
        omega
      rw [this]; simp
    have hpos := T.nonempty
    omega

theorem exists_one_of_count_pos {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : 0 < v.count 1) :
    ∃ p : Fin v.length, v.get p = 1 := by
  classical
  induction v with
  | nil => simp at hc
  | cons a v ih =>
      have hab := hb a (by simp)
      have hvb : ∀ x ∈ v, x = 0 ∨ x = 1 := fun x hx => hb x (by simp [hx])
      rcases hab with rfl | rfl
      · have hc' : 0 < v.count 1 := by simpa using hc
        obtain ⟨p, hp⟩ := ih hvb hc'
        refine ⟨p.succ, ?_⟩
        simpa using hp
      · refine ⟨0, ?_⟩
        simp

theorem wordLe_one_of_count_pos {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : 0 < v.count 1) :
    WordLe [1] v := by
  classical
  induction v with
  | nil => simp at hc
  | cons a v ih =>
      have hab := hb a (by simp)
      have hvb : ∀ x ∈ v, x = 0 ∨ x = 1 := fun x hx => hb x (by simp [hx])
      rcases hab with rfl | rfl
      · have hc' : 0 < v.count 1 := by simpa using hc
        exact WordLe.skip (ih hvb hc')
      · exact WordLe.cons le_rfl (WordLe.nil _)

theorem wordLe_two_ones_of_count_two {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : 1 < v.count 1) :
    WordLe [1,1] v := by
  classical
  induction v with
  | nil => simp at hc
  | cons a v ih =>
      have hab := hb a (by simp)
      have hvb : ∀ x ∈ v, x = 0 ∨ x = 1 := fun x hx => hb x (by simp [hx])
      rcases hab with rfl | rfl
      · have hc' : 1 < v.count 1 := by simpa using hc
        exact WordLe.skip (ih hvb hc')
      · have hc' : 0 < v.count 1 := by simpa using hc
        have h1 := wordLe_one_of_count_pos hvb hc'
        exact WordLe.cons le_rfl (by simpa using h1)

theorem wordLe_count_one_le {u v : List Nat}
    (h : WordLe u v) (hbu : ∀ x ∈ u, x = 0 ∨ x = 1)
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) :
    u.count 1 ≤ v.count 1 := by
  classical
  induction h with
  | nil => simp
  | @cons a b u v hab h ih =>
      have ha := hbu a (by simp)
      have hbu' : ∀ x ∈ u, x = 0 ∨ x = 1 := fun x hx => hbu x (by simp [hx])
      have hb := hbv b (by simp)
      have hbv' : ∀ x ∈ v, x = 0 ∨ x = 1 := fun x hx => hbv x (by simp [hx])
      have hcount : (a :: u).count 1 ≤ (b :: v).count 1 := by
        have h1 := ih hbu' hbv'
        rcases ha with ha0 | ha1
        · subst a
          rcases hb with hb0 | hb1
          · subst b
            simpa using h1
          · subst b
            simp; omega
        · subst a
          have hb1 : b = 1 := by rcases hb with h0 | h1 <;> omega
          subst b
          simp; omega
      exact hcount
  | @skip a u v b h ih =>
      have hbv' : ∀ x ∈ v, x = 0 ∨ x = 1 := fun x hx => hbv x (by simp [hx])
      have h1 := ih hbu hbv'
      have hcountb : v.count 1 ≤ (b :: v).count 1 := by
        have hb := hbv b (by simp)
        rcases hb with rfl | rfl
        <;> simp
      omega

theorem wordLe_replicate_zero (n : Nat) : ∀ (v : List Nat),
    WordLe (List.replicate n 0) v ↔ n ≤ v.length := by
  intro v
  induction v generalizing n with
  | nil =>
      cases n with
      | zero => simp [WordLe.nil]
      | succ n =>
          constructor
          · intro h; cases h
          · intro h; simp at h
  | cons b v ih =>
      cases n with
      | zero =>
          constructor
          · intro _; simp
          · intro _; exact WordLe.nil _
      | succ n =>
          constructor
          · intro h
            cases h with
            | cons hab htail =>
                have hlen := (ih n).mp htail
                simp; omega
            | skip htail =>
                have hlen := (ih (n+1)).mp htail
                simp at hlen ⊢
                omega
          · intro hlen
            simp at hlen
            exact WordLe.cons (Nat.zero_le b) ((ih n).mpr (by omega))

theorem wordLe_replicate_zero_of_le {n m : Nat} (h : n ≤ m) :
    WordLe (List.replicate n 0) (List.replicate m 0) :=
  (wordLe_replicate_zero n (List.replicate m 0)).mpr (by simpa using h)


theorem eq_replicate_zero_of_forall {l : List Nat}
    (h : ∀ x ∈ l, x = 0) : l = List.replicate l.length 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      subst x
      have hxs : ∀ y ∈ xs, y = 0 := fun y hy => h y (by simp [hy])
      have hrec := ih hxs
      rw [hrec]
      simp [List.replicate_succ, Nat.add_comm]

theorem exists_form_of_count_one {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 = 1) :
    ∃ a b, v = List.replicate a 0 ++ [1] ++ List.replicate b 0 := by
  classical
  induction v with
  | nil => simp at hc
  | cons x xs ih =>
      have hx := hb x (by simp)
      have hxsb : ∀ y ∈ xs, y = 0 ∨ y = 1 := fun y hy => hb y (by simp [hy])
      rcases hx with hx0 | hx1
      · subst x
        have hc' : xs.count 1 = 1 := by simpa using hc
        obtain ⟨a, b, hform⟩ := ih hxsb hc'
        refine ⟨a+1, b, ?_⟩
        rw [hform]
        simp [List.replicate_succ]
      · subst x
        have hc' : xs.count 1 = 0 := by simp at hc; omega
        have hzero : ∀ y ∈ xs, y = 0 := by
          intro y hy
          rcases hxsb y hy with hy0 | hy1
          · exact hy0
          · exfalso
            have : 0 < xs.count 1 := by
              exact List.count_pos_iff.mpr (by rw [← hy1]; exact hy)
            omega
        have hrep := eq_replicate_zero_of_forall hzero
        refine ⟨0, xs.length, ?_⟩
        rw [hrep]
        simp

theorem wordLe_zero_one_zero_of_one_at {v : List Nat} {a b p : Nat}
    (hp : p < v.length) (hget : v.get ⟨p, hp⟩ = 1)
    (ha : a ≤ p) (hb : p + b < v.length) :
    WordLe (List.replicate a 0 ++ [1] ++ List.replicate b 0) v := by
  classical
  have h1 : WordLe (List.replicate a 0) (List.take p v) := by
    apply (wordLe_replicate_zero a _).mpr
    rw [List.length_take]
    omega
  have hmid : WordLe [1] [v.get ⟨p, hp⟩] := by
    rw [hget]
    exact WordLe.cons le_rfl (WordLe.nil _)
  have h3 : WordLe (List.replicate b 0) (List.drop (p+1) v) := by
    apply (wordLe_replicate_zero b _).mpr
    rw [List.length_drop]
    omega
  have h12 := WordLe.append_append h1 (WordLe.append_append hmid h3)
  have hv_eq : List.take p v ++ [v.get ⟨p, hp⟩] ++ List.drop (p+1) v = v := by
    have hgetelem : v.get ⟨p, hp⟩ = v[p] := List.get_eq_getElem
    have hdrop : List.drop p v = v[p] :: List.drop (p+1) v :=
      List.drop_eq_getElem_cons hp
    calc
      List.take p v ++ [v.get ⟨p, hp⟩] ++ List.drop (p+1) v
          = List.take p v ++ ([v[p]] ++ List.drop (p+1) v) := by
              rw [hgetelem]; simp [List.append_assoc]
      _ = List.take p v ++ List.drop p v := by
              congr 1
              rw [List.singleton_append]
              exact hdrop.symm
      _ = v := List.take_append_drop p v
  simpa [List.append_assoc, hv_eq] using h12

theorem avoid_zero_one_zero_decomp {v : List Nat}
    (hbits : ∀ x ∈ v, x = 0 ∨ x = 1) {a b : Nat}
    (hav : ¬ WordLe (List.replicate a 0 ++ [1] ++ List.replicate b 0) v) :
    ∃ P Q z, P.length ≤ a ∧ Q.length ≤ b ∧
      v = P ++ List.replicate z 0 ++ Q := by
  classical
  by_cases hLa : v.length ≤ a
  · refine ⟨v, [], 0, hLa, by simp, by simp⟩
  · have hLgt : a < v.length := by omega
    by_cases hLab : v.length ≤ a + b
    · refine ⟨List.take a v, List.drop a v, 0, ?_, ?_, ?_⟩
      · rw [List.length_take]; omega
      · rw [List.length_drop]; omega
      · simp [List.take_append_drop]
    · have hLab_lt : a + b < v.length := by omega
      let P := List.take a v
      let Q := List.drop (v.length - b) v
      let z := v.length - a - b
      refine ⟨P, Q, z, ?_, ?_, ?_⟩
      · dsimp [P, z]
        rw [List.length_take]
        omega
      · dsimp [Q, z]
        rw [List.length_drop]
        omega
      · have hlenZ : (List.take z (List.drop a v)).length = z := by
          rw [List.length_take, List.length_drop]
          dsimp [z]
          omega
        have hmid_zero : List.take z (List.drop a v) = List.replicate z 0 := by
          apply List.ext_getElem
          · rw [List.length_take, List.length_drop, List.length_replicate]
            dsimp [z]
            omega
          · intro i h1 h2
            rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]
            have hi := i
            have hiLt : i < z := by
              rw [List.length_take, List.length_drop] at h1
              omega
            dsimp [z] at hiLt
            have hp : a + i < v.length := by omega
            have hpget : v.get ⟨a + i, hp⟩ = 0 := by
              have hbget := hbits (v.get ⟨a + i, hp⟩) (List.get_mem v ⟨a + i, hp⟩)
              rcases hbget with h0 | h1'
              · exact h0
              · exfalso
                apply hav
                exact wordLe_zero_one_zero_of_one_at hp h1' (by omega) (by omega)
            have hveq : v[a + i] = 0 := by
              rw [List.get_eq_getElem] at hpget
              exact hpget
            omega
        have hdropz : List.drop z (List.drop a v) = Q := by
          dsimp [Q]
          rw [List.drop_drop]
          congr 1
          dsimp [z]
          omega
        have hv_eq : v = P ++ (List.take z (List.drop a v) ++ List.drop z (List.drop a v)) := by
          dsimp [P]
          rw [List.take_append_drop z (List.drop a v)]
          exact (List.take_append_drop a v).symm
        rw [hv_eq, hmid_zero, hdropz]
        simp [List.append_assoc]


def bitsCode : List Nat → Nat
  | [] => 1
  | b :: w => 2 * bitsCode w + b

theorem bitsCode_pos (l : List Nat) : 1 ≤ bitsCode l := by
  induction l with
  | nil => simp [bitsCode]
  | cons b w ih => change 1 ≤ 2 * bitsCode w + b; omega

theorem bitsCode_lt {l : List Nat} (hbits : ∀ x ∈ l, x = 0 ∨ x = 1) :
    bitsCode l < 2 ^ (l.length + 1) := by
  induction l with
  | nil => simp [bitsCode]
  | cons b w ih =>
      have hb := hbits b (by simp)
      have hwb : ∀ x ∈ w, x = 0 ∨ x = 1 := fun x hx => hbits x (by simp [hx])
      have hrec := ih hwb
      have hb1 : b ≤ 1 := by rcases hb with rfl | rfl <;> omega
      change 2 * bitsCode w + b < 2 ^ (w.length + 1 + 1)
      rw [show w.length + 1 + 1 = (w.length + 1) + 1 by omega, Nat.pow_succ]
      omega

theorem bitsCode_inj {l₁ l₂ : List Nat}
    (hb₁ : ∀ x ∈ l₁, x = 0 ∨ x = 1)
    (hb₂ : ∀ x ∈ l₂, x = 0 ∨ x = 1)
    (he : bitsCode l₁ = bitsCode l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons b w =>
          have hb := hb₂ b (by simp)
          have hpos := bitsCode_pos w
          symm at he
          change 2 * bitsCode w + b = 1 at he
          rcases hb with rfl | rfl <;> omega
  | cons a w ih =>
      cases l₂ with
      | nil =>
          have hb := hb₁ a (by simp)
          have hpos := bitsCode_pos w
          change 2 * bitsCode w + a = 1 at he
          rcases hb with rfl | rfl <;> omega
      | cons b v =>
          have ha := hb₁ a (by simp)
          have hb := hb₂ b (by simp)
          have hwa : ∀ x ∈ w, x = 0 ∨ x = 1 := fun x hx => hb₁ x (by simp [hx])
          have hvb : ∀ x ∈ v, x = 0 ∨ x = 1 := fun x hx => hb₂ x (by simp [hx])
          change 2 * bitsCode w + a = 2 * bitsCode v + b at he
          have hab : a = b := by
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
          subst b
          have hcodes : bitsCode w = bitsCode v := by omega
          rw [ih hwa hvb hcodes]


theorem tail_o0_bound (m L : Nat) (rest : Fin m → RootedTree)
    (hbits : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1)
    (havoid : ∀ k, ¬ WordLe (List.replicate L 0) (rest k).word)
    (hbad : ∀ i j, i < j → ¬ Embeds (rest i) (rest j))
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (rest i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i)) :
    m ≤ 2 ^ L := by
  classical
  let code : Fin m → Fin (2 ^ L) := fun k =>
    ⟨bitsCode (rest k).word, by
      have hlenlt : (rest k).word.length < L := by
        have hav := havoid k
        rw [wordLe_replicate_zero] at hav
        omega
      have hlt := bitsCode_lt (hbits k)
      have hlePow : (rest k).word.length + 1 ≤ L := by omega
      have hpow : 2 ^ ((rest k).word.length + 1) ≤ 2 ^ L :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hlePow
      omega⟩
  have hinj : Function.Injective code := by
    intro i j he
    have hval : bitsCode (rest i).word = bitsCode (rest j).word := congrArg Fin.val he
    have hword : (rest i).word = (rest j).word :=
      bitsCode_inj (hbits i) (hbits j) hval
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · apply hbad i j hij
      exact embeds_of_wordLe _ _ (hs i) (hf i) (hs j) (hf j)
        (by rw [hword]; exact WordLe.refl _)
    · apply hbad j i hji
      exact embeds_of_wordLe _ _ (hs j) (hf j) (hs i) (hf i)
        (by rw [← hword]; exact WordLe.refl _)
  have hcard := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_fin] using hcard


theorem pairCode_inj {P Q P' Q' : List Nat} {B : Nat}
    (hQ : bitsCode Q < 2 ^ B) (hQ' : bitsCode Q' < 2 ^ B)
    (he : bitsCode P * 2 ^ B + bitsCode Q =
      bitsCode P' * 2 ^ B + bitsCode Q') :
    bitsCode P = bitsCode P' ∧ bitsCode Q = bitsCode Q' := by
  classical
  let M := 2 ^ B
  have hMpos : 0 < M := by dsimp [M]; exact Nat.pow_pos (by decide : 0 < 2)
  have hmod := congrArg (fun x : Nat => x % M) he
  have hQmod : (bitsCode P * M + bitsCode Q) % M = bitsCode Q := by
    rw [Nat.mul_comm (bitsCode P) M]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hQ]
  have hQ'mod : (bitsCode P' * M + bitsCode Q') % M = bitsCode Q' := by
    rw [Nat.mul_comm (bitsCode P') M]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hQ']
  rw [hQmod, hQ'mod] at hmod
  have hdiv := congrArg (fun x : Nat => x / M) he
  have hQdiv : bitsCode Q / M = 0 := Nat.div_eq_of_lt hQ
  have hQ'div : bitsCode Q' / M = 0 := Nat.div_eq_of_lt hQ'
  have hPdiv : (bitsCode P * M + bitsCode Q) / M = bitsCode P := by
    rw [Nat.mul_comm (bitsCode P) M]
    rw [Nat.mul_add_div hMpos, hQdiv]
    omega
  have hP'div : (bitsCode P' * M + bitsCode Q') / M = bitsCode P' := by
    rw [Nat.mul_comm (bitsCode P') M]
    rw [Nat.mul_add_div hMpos, hQ'div]
    omega
  rw [hPdiv, hP'div] at hdiv
  exact ⟨hdiv, hmod⟩

theorem tail_o1_bound (m a b : Nat) (rest : Fin m → RootedTree)
    (hab : a + b ≤ 3)
    (hbits : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1)
    (hcost : ∀ k, (rest k).word.length + (rest k).word.count 1 ≤ 6 + k.val)
    (havoid : ∀ k, ¬ WordLe (List.replicate a 0 ++ [1] ++ List.replicate b 0) (rest k).word)
    (hbad : ∀ i j, i < j → ¬ Embeds (rest i) (rest j))
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (rest i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i)) :
    37 + m ≤ 38 * 2 ^ 32 := by
  classical
  have hdecomp : ∀ k : Fin m,
      ∃ P Q z, P.length ≤ a ∧ Q.length ≤ b ∧
        (rest k).word = P ++ List.replicate z 0 ++ Q :=
    fun k => avoid_zero_one_zero_decomp (hbits k) (havoid k)
  choose P Q z hspec using hdecomp
  have hPlen (k : Fin m) : (P k).length ≤ a := (hspec k).1
  have hQlen (k : Fin m) : (Q k).length ≤ b := (hspec k).2.1
  have hveq (k : Fin m) : (rest k).word = P k ++ List.replicate (z k) 0 ++ Q k :=
    (hspec k).2.2
  have hPbits (k : Fin m) : ∀ x ∈ P k, x = 0 ∨ x = 1 := by
    intro x hx
    apply hbits k x
    rw [hveq k]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have hQbits (k : Fin m) : ∀ x ∈ Q k, x = 0 ∨ x = 1 := by
    intro x hx
    apply hbits k x
    rw [hveq k]
    exact List.mem_append_right _ hx
  let tag : Fin m → Nat := fun k =>
    bitsCode (P k) * 2 ^ (b + 1) + bitsCode (Q k)
  let level : Fin m → Nat := fun k => z k
  have hQcode_lt (k : Fin m) : bitsCode (Q k) < 2 ^ (b + 1) := by
    have hlt := bitsCode_lt (hQbits k)
    have hle : (Q k).length + 1 ≤ b + 1 := by have := hQlen k; omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
  have htag_lt (k : Fin m) : tag k < 32 := by
    dsimp [tag]
    have hltP := bitsCode_lt (hPbits k)
    have hQlt := hQcode_lt k
    have hleP : (P k).length + 1 ≤ a + 1 := by have := hPlen k; omega
    have hPlt : bitsCode (P k) < 2 ^ (a + 1) :=
      lt_of_lt_of_le hltP (Nat.pow_le_pow_right (by decide : 0 < 2) hleP)
    let N := 2 ^ (b + 1)
    have hQsucc : bitsCode (Q k) + 1 ≤ N := by
      dsimp [N]
      have := hQcode_lt k
      omega
    have hPsucc : bitsCode (P k) + 1 ≤ 2 ^ (a + 1) := by omega
    have hstep : bitsCode (P k) * N + bitsCode (Q k) + 1 ≤
        (bitsCode (P k) + 1) * N := by
      calc
        bitsCode (P k) * N + bitsCode (Q k) + 1
            = bitsCode (P k) * N + (bitsCode (Q k) + 1) := by omega
        _ ≤ bitsCode (P k) * N + N := Nat.add_le_add_left hQsucc _
        _ = (bitsCode (P k) + 1) * N := by ring
    have hpow : 2 ^ (a + 1) * N = 2 ^ (a + b + 2) := by
      dsimp [N]
      rw [← Nat.pow_add]
      congr 1
      omega
    have hlePow : 2 ^ (a + b + 2) ≤ 2 ^ 5 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hbound : bitsCode (P k) * N + bitsCode (Q k) + 1 ≤ 32 := by
      calc
        bitsCode (P k) * N + bitsCode (Q k) + 1
            ≤ (bitsCode (P k) + 1) * N := hstep
        _ ≤ 2 ^ (a + 1) * N := Nat.mul_le_mul_right N hPsucc
        _ = 2 ^ (a + b + 2) := hpow
        _ ≤ 2 ^ 5 := hlePow
        _ = 32 := by norm_num
    dsimp [N] at hbound
    omega
  have htag_cost (k : Fin m) : tag k + level k ≤ 37 + k.val := by
    have hzle : z k ≤ (rest k).word.length := by
      have hlen := congrArg List.length (hveq k)
      rw [List.length_append, List.length_append, List.length_replicate] at hlen
      omega
    have hwc := hcost k
    have ht := htag_lt k
    dsimp [level]
    omega
  have hdesc (i j : Fin m) (hij : i < j) (he : tag i = tag j) :
      level j < level i := by
    by_contra hn
    have hle : level i ≤ level j := by omega
    dsimp [tag] at he
    have hp := pairCode_inj (hQcode_lt i) (hQcode_lt j) he
    have hPeq : P i = P j := bitsCode_inj (hPbits i) (hPbits j) hp.1
    have hQeq : Q i = Q j := bitsCode_inj (hQbits i) (hQbits j) hp.2
    have hwle : WordLe (rest i).word (rest j).word := by
      rw [hveq i, hveq j, hPeq, hQeq]
      have hinner := WordLe.append_append (wordLe_replicate_zero_of_le hle)
        (WordLe.refl (Q j))
      have hall := WordLe.append_append (WordLe.refl (P j)) hinner
      simpa [List.append_assoc] using hall
    exact hbad i j hij (embeds_of_wordLe _ _ (hs i) (hf i) (hs j) (hf j) hwle)
  have hbdd := colored_desc_bound tag level htag_lt htag_cost hdesc
  simpa only [level] using hbdd


theorem all_zero_of_count_zero {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 = 0) :
    v = List.replicate v.length 0 := by
  apply eq_replicate_zero_of_forall
  intro x hx
  rcases hb x hx with h0 | h1
  · exact h0
  · exfalso
    have hpos : 0 < v.count 1 := List.count_pos_iff.mpr (by rw [← h1]; exact hx)
    omega

theorem count_one_replicate_zero (n : Nat) : (List.replicate n 0).count 1 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.count_cons]; simp [ih]

theorem count_one_form (a b : Nat) :
    (List.replicate a 0 ++ [1] ++ List.replicate b 0).count 1 = 1 := by
  simp [List.count_append, count_one_replicate_zero]

def firstOneIdx : List Nat → Nat
  | [] => 0
  | x :: w => if x = 1 then 0 else firstOneIdx w + 1

theorem form_of_firstOneIdx {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 = 1) :
    v = List.replicate (firstOneIdx v) 0 ++ [1] ++
      List.replicate (v.length - firstOneIdx v - 1) 0 := by
  classical
  induction v with
  | nil => simp at hc
  | cons x w ih =>
      have hx := hb x (by simp)
      have hwb : ∀ y ∈ w, y = 0 ∨ y = 1 := fun y hy => hb y (by simp [hy])
      rcases hx with hx0 | hx1
      · subst x
        have hc' : w.count 1 = 1 := by simpa using hc
        have hrec := ih hwb hc'
        have hidx : firstOneIdx (0 :: w) = firstOneIdx w + 1 := by
          simp [firstOneIdx]
        have hlen : (0 :: w).length - firstOneIdx (0 :: w) - 1 =
            w.length - firstOneIdx w - 1 := by
          rw [hidx]; simp
        rw [hlen, hidx]
        calc
          0 :: w = 0 :: (List.replicate (firstOneIdx w) 0 ++ [1] ++
              List.replicate (w.length - firstOneIdx w - 1) 0) :=
                congrArg (List.cons 0) hrec
          _ = List.replicate (firstOneIdx w + 1) 0 ++ [1] ++
              List.replicate (w.length - firstOneIdx w - 1) 0 := by
                rw [List.replicate_succ]
                simp [List.append_assoc]
      · subst x
        have hc' : w.count 1 = 0 := by simp at hc; omega
        have hwzero := all_zero_of_count_zero hwb hc'
        have hidx : firstOneIdx (1 :: w) = 0 := by
          simp [firstOneIdx]
        have hlen : (1 :: w).length - firstOneIdx (1 :: w) - 1 = w.length := by
          rw [hidx]; simp
        rw [hlen, hidx]
        simp only [List.replicate_zero, List.nil_append]
        rw [hwzero]
        simp

noncomputable def coord11A (v : List Nat) : Nat :=
  if v.count 1 = 0 then v.length else firstOneIdx v + 1

noncomputable def coord11B (v : List Nat) : Nat :=
  if v.count 1 = 0 then 0 else v.length - firstOneIdx v

theorem coord11_sum_eq {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 ≤ 1) :
    coord11A v + coord11B v = v.length + v.count 1 := by
  classical
  by_cases hz : v.count 1 = 0
  · simp [coord11A, coord11B, hz]
  · have hc1 : v.count 1 = 1 := by omega
    have hform := form_of_firstOneIdx hb hc1
    have hlen := congrArg List.length hform
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    simp [coord11A, coord11B, hz, hc1]
    omega

theorem wordLe_of_coord11 {u v : List Nat}
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hcu : u.count 1 ≤ 1) (hcv : v.count 1 ≤ 1)
    (hA : coord11A u ≤ coord11A v) (hB : coord11B u ≤ coord11B v) :
    WordLe u v := by
  classical
  by_cases huz : u.count 1 = 0 <;> by_cases hvz : v.count 1 = 0
  · have hu := all_zero_of_count_zero hbu huz
    have hv := all_zero_of_count_zero hbv hvz
    have hAu : coord11A u = u.length := by simp [coord11A, huz]
    have hAv : coord11A v = v.length := by simp [coord11A, hvz]
    rw [hAu, hAv] at hA
    rw [hu, hv]
    exact wordLe_replicate_zero_of_le hA
  · have hu := all_zero_of_count_zero hbu huz
    have hvc1 : v.count 1 = 1 := by omega
    have hformv := form_of_firstOneIdx hbv hvc1
    have hlenv := congrArg List.length hformv
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlenv
    have hAu : coord11A u = u.length := by simp [coord11A, huz]
    have hAv : coord11A v = firstOneIdx v + 1 := by simp [coord11A, hvz]
    rw [hAu, hAv] at hA
    rw [hu]
    apply (wordLe_replicate_zero u.length v).mpr
    have hzle : firstOneIdx v + 1 ≤ v.length := by omega
    omega
  · have huc1 : u.count 1 = 1 := by omega
    have hformu := form_of_firstOneIdx hbu huc1
    have hlenu := congrArg List.length hformu
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlenu
    have hBv : coord11B v = 0 := by simp [coord11B, hvz]
    rw [hBv] at hB
    have hBu : coord11B u = u.length - firstOneIdx u := by simp [coord11B, huz]
    have hpos : 0 < coord11B u := by
      rw [hBu]
      omega
    omega
  · have huc1 : u.count 1 = 1 := by omega
    have hvc1 : v.count 1 = 1 := by omega
    have hformu := form_of_firstOneIdx hbu huc1
    have hformv := form_of_firstOneIdx hbv hvc1
    have hlenu := congrArg List.length hformu
    have hlenv := congrArg List.length hformv
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlenu hlenv
    have hAu : coord11A u = firstOneIdx u + 1 := by simp [coord11A, huz]
    have hAv : coord11A v = firstOneIdx v + 1 := by simp [coord11A, hvz]
    have hBu : coord11B u = u.length - firstOneIdx u := by simp [coord11B, huz]
    have hBv : coord11B v = v.length - firstOneIdx v := by simp [coord11B, hvz]
    rw [hAu, hAv] at hA
    rw [hBu, hBv] at hB
    rw [hformu, hformv]
    apply WordLe.append_append
    · exact WordLe.append_append (wordLe_replicate_zero_of_le (by omega))
        (WordLe.cons le_rfl (WordLe.nil _))
    · exact wordLe_replicate_zero_of_le (by omega)


theorem tail_o11_bound (m : Nat) (rest : Fin m → RootedTree)
    (hbits : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1)
    (hcost : ∀ k, (rest k).word.length + (rest k).word.count 1 ≤ 6 + k.val)
    (havoid : ∀ k, ¬ WordLe [1,1] (rest k).word)
    (hbad : ∀ i j, i < j → ¬ Embeds (rest i) (rest j))
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (rest i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i)) :
    m ≤ 896 := by
  classical
  have hc_le (k : Fin m) : (rest k).word.count 1 ≤ 1 := by
    by_contra hn
    have h2 : 1 < (rest k).word.count 1 := by omega
    exact havoid k (wordLe_two_ones_of_count_two (hbits k) h2)
  let A : Fin m → Nat := fun k => coord11A (rest k).word
  let B : Fin m → Nat := fun k => coord11B (rest k).word
  have hsum : ∀ k, A k + B k ≤ 6 + k.val := by
    intro k
    have h := coord11_sum_eq (hbits k) (hc_le k)
    have hc := hcost k
    dsimp [A, B]
    omega
  have hbad2 : ∀ i j, i < j → ¬ (A i ≤ A j ∧ B i ≤ B j) := by
    intro i j hij hle
    apply hbad i j hij
    exact embeds_of_wordLe _ _ (hs i) (hf i) (hs j) (hf j)
      (wordLe_of_coord11 (hbits i) (hbits j) (hc_le i) (hc_le j) hle.1 hle.2)
  have hprod := product2_bound (T := 6) A B hsum hbad2
  have : (2 * 6 + 2) * 2 ^ 6 = 896 := by norm_num
  omega


theorem product2_T2_bound {n : Nat} (A B : Fin n → Nat)
    (hcost : ∀ i, A i + B i ≤ 2 + i.val)
    (hbad : ∀ i j, i < j → ¬ (A i ≤ A j ∧ B i ≤ B j)) :
    n ≤ 14 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  let i0 : Fin n := ⟨0, hn⟩
  let a0 := A i0
  let b0 := B i0
  have hsum0 : a0 + b0 ≤ 2 := by simpa [i0, a0, b0] using hcost i0
  let f : Fin (n-1) → Fin n := fun k => ⟨k.val + 1, by have := k.isLt; omega⟩
  let region1 : Fin (n-1) → Prop := fun k => A (f k) < a0
  let tag : Fin (n-1) → Nat := fun k =>
    if region1 k then A (f k) else a0 + B (f k)
  let level : Fin (n-1) → Nat := fun k =>
    if region1 k then B (f k) else A (f k) - a0
  have htag_lt : ∀ k, tag k < 2 := by
    intro k
    have hbad0 : ¬ (a0 ≤ A (f k) ∧ b0 ≤ B (f k)) := by
      have hlt : i0 < f k := by change (0:Nat) < k.val+1; omega
      simpa [a0, b0] using hbad i0 (f k) hlt
    have hc := hcost (f k)
    have hfk : (f k).val = k.val + 1 := rfl
    by_cases hlt : region1 k
    · have hA : A (f k) < a0 := hlt
      have ht : tag k = A (f k) := by simp [tag, hlt]
      rw [ht]; omega
    · have hB : B (f k) < b0 := by
        by_contra hge
        exact hbad0 ⟨by omega, by omega⟩
      have ht : tag k = a0 + B (f k) := by simp [tag, hlt]
      rw [ht]; omega
  have hsum : ∀ k, tag k + level k ≤ 3 + k.val := by
    intro k
    have hc := hcost (f k)
    have hfk : (f k).val = k.val + 1 := rfl
    by_cases hlt : region1 k
    · have ht : tag k = A (f k) := by simp [tag, hlt]
      have hl : level k = B (f k) := by simp [level, hlt]
      rw [ht, hl]; omega
    · have ht : tag k = a0 + B (f k) := by simp [tag, hlt]
      have hA : a0 ≤ A (f k) := by
        have hbad0 : ¬ (a0 ≤ A (f k) ∧ b0 ≤ B (f k)) := by
          have hlti : i0 < f k := by change (0:Nat) < k.val+1; omega
          simpa [a0, b0] using hbad i0 (f k) hlti
        by_contra hle
        have hA' : A (f k) < a0 := by omega
        exact hlt hA'
      have hl : level k = A (f k) - a0 := by simp [level, hlt]
      rw [ht, hl]; omega
  have hdesc : ∀ k l : Fin (n-1), k < l → tag k = tag l → level l < level k := by
    intro k l hkl hteq
    have hij : f k < f l := by
      change k.val + 1 < l.val + 1
      have := hkl
      omega
    have hnot : ¬ (A (f k) ≤ A (f l) ∧ B (f k) ≤ B (f l)) := hbad (f k) (f l) hij
    by_cases hk : region1 k <;> by_cases hl : region1 l
    · have hkA : A (f k) < a0 := hk
      have hlA : A (f l) < a0 := hl
      have htk : tag k = A (f k) := by simp [tag, hk]
      have htl : tag l = A (f l) := by simp [tag, hl]
      have hlvk : level k = B (f k) := by simp [level, hk]
      have hlvl : level l = B (f l) := by simp [level, hl]
      rw [htk, htl] at hteq
      rw [hlvk, hlvl]
      by_contra hle
      exact hnot ⟨le_of_eq hteq, by omega⟩
    · have htk : tag k = A (f k) := by simp [tag, hk]
      have htl : tag l = a0 + B (f l) := by simp [tag, hl]
      rw [htk, htl] at hteq
      omega
    · have htk : tag k = a0 + B (f k) := by simp [tag, hk]
      have htl : tag l = A (f l) := by simp [tag, hl]
      rw [htk, htl] at hteq
      omega
    · have htk : tag k = a0 + B (f k) := by simp [tag, hk]
      have htl : tag l = a0 + B (f l) := by simp [tag, hl]
      rw [htk, htl] at hteq
      have hBeq : B (f k) = B (f l) := by omega
      have hlAk : level k = A (f k) - a0 := by simp [level, hk]
      have hlAl : level l = A (f l) - a0 := by simp [level, hl]
      have hAk : a0 ≤ A (f k) := by
        by_contra hle
        have hA' : A (f k) < a0 := by omega
        exact hk hA'
      have hAl : a0 ≤ A (f l) := by
        by_contra hle
        have hA' : A (f l) < a0 := by omega
        exact hl hA'
      rw [hlAk, hlAl]
      by_contra hle
      have hAle : A (f k) ≤ A (f l) := by omega
      exact hnot ⟨hAle, le_of_eq hBeq⟩
  have hbdd := colored_desc_bound (n := n-1) (t := 3) (K := 2) tag level htag_lt hsum hdesc
  change 3 + (n - 1) ≤ (3 + 1) * 2 ^ 2 at hbdd
  omega


def secondOneIdx : List Nat → Nat
  | [] => 0
  | x :: w => if x = 1 then firstOneIdx w + 1 else secondOneIdx w + 1

theorem form_of_count_two {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 = 2) :
    v = List.replicate (firstOneIdx v) 0 ++ [1] ++
      List.replicate (secondOneIdx v - firstOneIdx v - 1) 0 ++ [1] ++
      List.replicate (v.length - secondOneIdx v - 1) 0 := by
  classical
  induction v with
  | nil => simp at hc
  | cons x w ih =>
      have hx := hb x (by simp)
      have hwb : ∀ y ∈ w, y = 0 ∨ y = 1 := fun y hy => hb y (by simp [hy])
      rcases hx with hx0 | hx1
      · subst x
        have hc' : w.count 1 = 2 := by simpa using hc
        have hrec := ih hwb hc'
        have hidx1 : firstOneIdx (0 :: w) = firstOneIdx w + 1 := by simp [firstOneIdx]
        have hidx2 : secondOneIdx (0 :: w) = secondOneIdx w + 1 := by
          simp [secondOneIdx]
        have hmid : secondOneIdx (0 :: w) - firstOneIdx (0 :: w) - 1 =
            secondOneIdx w - firstOneIdx w - 1 := by rw [hidx1, hidx2]; omega
        have hlast : (0 :: w).length - secondOneIdx (0 :: w) - 1 =
            w.length - secondOneIdx w - 1 := by
          rw [hidx2]; simp
        rw [hmid, hlast, hidx1]
        calc
          0 :: w = 0 :: (List.replicate (firstOneIdx w) 0 ++ [1] ++
              List.replicate (secondOneIdx w - firstOneIdx w - 1) 0 ++ [1] ++
              List.replicate (w.length - secondOneIdx w - 1) 0) :=
                congrArg (List.cons 0) hrec
          _ = List.replicate (firstOneIdx w + 1) 0 ++ [1] ++
              List.replicate (secondOneIdx w - firstOneIdx w - 1) 0 ++ [1] ++
              List.replicate (w.length - secondOneIdx w - 1) 0 := by
                rw [List.replicate_succ]; simp [List.append_assoc]
      · subst x
        have hc' : w.count 1 = 1 := by simp at hc; omega
        have hrec := form_of_firstOneIdx hwb hc'
        have hidx1 : firstOneIdx (1 :: w) = 0 := by simp [firstOneIdx]
        have hidx2 : secondOneIdx (1 :: w) = firstOneIdx w + 1 := by
          simp [secondOneIdx]
        have hmid : secondOneIdx (1 :: w) - firstOneIdx (1 :: w) - 1 =
            firstOneIdx w := by rw [hidx1, hidx2]; omega
        have hlast : (1 :: w).length - secondOneIdx (1 :: w) - 1 =
            w.length - firstOneIdx w - 1 := by
          rw [hidx2]; simp
        rw [hmid, hlast, hidx1]
        calc
          1 :: w = 1 :: (List.replicate (firstOneIdx w) 0 ++ [1] ++
              List.replicate (w.length - firstOneIdx w - 1) 0) :=
                congrArg (List.cons 1) hrec
          _ = List.replicate 0 0 ++ [1] ++
              List.replicate (firstOneIdx w) 0 ++ [1] ++
              List.replicate (w.length - firstOneIdx w - 1) 0 := by
                simp [List.append_assoc]

noncomputable def twoA (v : List Nat) : Nat := firstOneIdx v
noncomputable def twoB (v : List Nat) : Nat := secondOneIdx v - firstOneIdx v - 1
noncomputable def twoC (v : List Nat) : Nat := v.length - secondOneIdx v - 1

def formList (a b c : Nat) : List Nat :=
  List.replicate a 0 ++ ([1] ++ (List.replicate b 0 ++ ([1] ++ List.replicate c 0)))

theorem form_of_count_two_ABC {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 = 2) :
    v = formList (twoA v) (twoB v) (twoC v) := by
  have h := form_of_count_two hb hc
  simpa [formList, twoA, twoB, twoC, List.append_assoc] using h

theorem length_of_count_two_form {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 = 2) :
    v.length = twoA v + twoB v + twoC v + 2 := by
  have hform := form_of_count_two_ABC hb hc
  have hlen := congrArg List.length hform
  simp only [formList, List.length_append, List.length_replicate, List.length_singleton] at hlen
  omega

theorem wordLe_of_two_coord {u v : List Nat}
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hcu : u.count 1 = 2) (hcv : v.count 1 = 2)
    (hA : twoA u ≤ twoA v) (hB : twoB u ≤ twoB v) (hC : twoC u ≤ twoC v) :
    WordLe u v := by
  rw [form_of_count_two_ABC hbu hcu, form_of_count_two_ABC hbv hcv]
  have hZA := wordLe_replicate_zero_of_le hA
  have hZB := wordLe_replicate_zero_of_le hB
  have hZC := wordLe_replicate_zero_of_le hC
  have hOne : WordLe [1] [1] := WordLe.cons le_rfl (WordLe.nil _)
  have hAB := WordLe.append_append
    (WordLe.append_append (WordLe.append_append hZA hOne) hZB) hOne
  have hall := WordLe.append_append hAB hZC
  simpa [formList, List.append_assoc] using hall


theorem wordLe_01_of_one_at_pos_ge_one {w : List Nat} {q : Nat}
    (hq : q < w.length) (hpos : 1 ≤ q) (hget : w.get ⟨q, hq⟩ = 1) :
    WordLe [0,1] w := by
  induction w generalizing q with
  | nil => simp at hq
  | cons x w ih =>
      cases q with
      | zero => omega
      | succ q' =>
          have hq' : q' < w.length := by simpa using hq
          have hget' : w.get ⟨q', hq'⟩ = 1 := by
            have := hget
            simpa using this
          by_cases hq0 : q' = 0
          · subst q'
            have hwget : w.get ⟨0, hq'⟩ = 1 := hget'
            cases w with
            | nil => simp at hq'
            | cons y ys =>
                have hy : y = 1 := by simpa using hwget
                subst y
                exact WordLe.cons (Nat.zero_le x) (WordLe.cons le_rfl (WordLe.nil _))
          · have hqpos : 1 ≤ q' := by omega
            have hrec := ih (q := q') hq' hqpos hget'
            exact WordLe.skip hrec

theorem wordLe_101_of_two_ones_gap : ∀ {v : List Nat} {p q : Fin v.length},
    p.val + 1 < q.val → v.get p = 1 → v.get q = 1 → WordLe [1,0,1] v := by
  intro v
  induction v with
  | nil => intro p q _ _ _; exact Fin.elim0 p
  | cons x w ih =>
      intro p q hgap hp hq
      by_cases hp0 : p.val = 0
      · have hpx : x = 1 := by
          have h := hp
          have hpfin : p = ⟨0, by simpa using p.isLt⟩ := Fin.ext hp0
          rw [hpfin] at h
          simpa using h
        subst x
        have hqv : 2 ≤ q.val := by omega
        let q' : Fin w.length := ⟨q.val - 1, by
          have := q.isLt
          have hlen : (1 :: w).length = w.length + 1 := rfl
          omega⟩
        have hqget : w.get q' = 1 := by
          have hqeq : q = q'.succ := by
            apply Fin.ext
            dsimp [q']
            omega
          have h := hq
          rw [hqeq] at h
          simpa using h
        have hqpos : 1 ≤ q'.val := by dsimp [q']; omega
        have h01 := wordLe_01_of_one_at_pos_ge_one q'.isLt hqpos hqget
        exact WordLe.cons le_rfl h01
      · have hpgt : 0 < p.val := by omega
        have hplt : p.val < w.length + 1 := by simpa using p.isLt
        have hqlt : q.val < w.length + 1 := by simpa using q.isLt
        let p' : Fin w.length := ⟨p.val - 1, by omega⟩
        let q' : Fin w.length := ⟨q.val - 1, by omega⟩
        have hpeq : p = p'.succ := by
          apply Fin.ext; dsimp [p']; omega
        have hqeq : q = q'.succ := by
          apply Fin.ext; dsimp [q']; omega
        have hpg : w.get p' = 1 := by
          have h := hp; rw [hpeq] at h; simpa using h
        have hqg : w.get q' = 1 := by
          have h := hq; rw [hqeq] at h; simpa using h
        have hgap' : p'.val + 1 < q'.val := by
          dsimp [p', q']
          have hpq : p.val < q.val := by omega
          omega
        have hrec := ih hgap' hpg hqg
        exact WordLe.skip hrec


theorem getElem?_form_first (a b c : Nat) :
    (formList a b c)[a]? = some 1 := by
  dsimp [formList]
  simp [List.getElem?_append, List.getElem?_replicate, List.length_append]

theorem getElem?_form_second (a b c : Nat) :
    (formList a b c)[a + b + 1]? = some 1 := by
  dsimp [formList]
  rw [List.getElem?_append]
  have hnot1 : ¬ (a + b + 1 < (List.replicate a 0).length) := by simp; omega
  rw [if_neg hnot1]
  have hsub1 : a + b + 1 - (List.replicate a 0).length = b + 1 := by simp; omega
  rw [hsub1]
  change ([1] ++ (List.replicate b 0 ++ ([1] ++ List.replicate c 0)))[b + 1]? = some 1
  rw [List.getElem?_append]
  have hnot2 : ¬ (b + 1 < ([1] : List Nat).length) := by simp
  rw [if_neg hnot2]
  have hsub2 : b + 1 - ([1] : List Nat).length = b := by simp
  rw [hsub2]
  rw [List.getElem?_append]
  have hnot3 : ¬ (b < (List.replicate b 0).length) := by simp
  rw [if_neg hnot3]
  have hsub3 : b - (List.replicate b 0).length = 0 := by simp
  rw [hsub3]
  rfl

theorem get_form_first (a b c : Nat) :
    (formList a b c).get ⟨a, by simp [formList]⟩ = 1 := by
  rw [List.get_eq_getElem]
  exact (List.getElem?_eq_some_iff.mp (getElem?_form_first a b c)).2

theorem get_form_second (a b c : Nat) :
    (formList a b c).get ⟨a + b + 1, by
      simp only [formList, List.length_append, List.length_replicate, List.length_singleton]
      omega⟩ = 1 := by
  rw [List.get_eq_getElem]
  exact (List.getElem?_eq_some_iff.mp (getElem?_form_second a b c)).2

theorem get_first_one_of_count_two {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 = 2) :
    v.get ⟨twoA v, by
      have hlen := length_of_count_two_form hb hc
      omega⟩ = 1 := by
  have hform := form_of_count_two_ABC hb hc
  have hopt : v[twoA v]? = some 1 := by
    nth_rewrite 1 [hform]
    exact getElem?_form_first (twoA v) (twoB v) (twoC v)
  rw [List.get_eq_getElem]
  exact (List.getElem?_eq_some_iff.mp hopt).2

theorem get_second_one_of_count_two {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 = 2) :
    v.get ⟨twoA v + twoB v + 1, by
      have hlen := length_of_count_two_form hb hc
      omega⟩ = 1 := by
  have hform := form_of_count_two_ABC hb hc
  have hopt : v[twoA v + twoB v + 1]? = some 1 := by
    nth_rewrite 1 [hform]
    exact getElem?_form_second (twoA v) (twoB v) (twoC v)
  rw [List.get_eq_getElem]
  exact (List.getElem?_eq_some_iff.mp hopt).2


theorem wordLe_101_of_count_ge_three {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : 3 ≤ v.count 1) :
    WordLe [1,0,1] v := by
  classical
  induction v with
  | nil => simp at hc
  | cons x w ih =>
      have hx := hb x (by simp)
      have hwb : ∀ y ∈ w, y = 0 ∨ y = 1 := fun y hy => hb y (by simp [hy])
      rcases hx with hx0 | hx1
      · subst x
        have hc' : 3 ≤ w.count 1 := by simpa using hc
        exact WordLe.skip (ih hwb hc')
      · subst x
        have hcwpos : 2 ≤ w.count 1 := by simp at hc; omega
        by_cases hw3 : 3 ≤ w.count 1
        · exact WordLe.skip (ih hwb hw3)
        · have hcw : w.count 1 = 2 := by omega
          let q : Fin w.length := ⟨twoA w + twoB w + 1, by
            have hlen := length_of_count_two_form hwb hcw
            omega⟩
          have hqval : 1 ≤ q.val := by dsimp [q]; omega
          have hqget : w.get q = 1 := by
            dsimp [q]
            exact get_second_one_of_count_two hwb hcw
          have h01 := wordLe_01_of_one_at_pos_ge_one q.isLt hqval hqget
          exact WordLe.cons le_rfl h01

theorem wordLe_one_form_of_coords {u v : List Nat}
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hcu : u.count 1 = 1) (hcv : v.count 1 = 1)
    (hz : firstOneIdx u ≤ firstOneIdx v)
    (hw : u.length - firstOneIdx u - 1 ≤ v.length - firstOneIdx v - 1) :
    WordLe u v := by
  have hfu := form_of_firstOneIdx hbu hcu
  have hfv := form_of_firstOneIdx hbv hcv
  rw [hfu, hfv]
  have hA := wordLe_replicate_zero_of_le hz
  have hB := wordLe_replicate_zero_of_le hw
  have hOne : WordLe [1] [1] := WordLe.cons le_rfl (WordLe.nil _)
  have h := WordLe.append_append (WordLe.append_append hA hOne) hB
  simpa only [List.append_assoc] using h

theorem form_one_layer (z w : Nat) :
    (List.replicate z 0 ++ [1] ++ List.replicate w 0)[z]? = some 1 := by
  simp only [List.append_assoc]
  rw [List.getElem?_append]
  have hnot : ¬ (z < (List.replicate z 0).length) := by simp
  rw [if_neg hnot]
  have hsub : z - (List.replicate z 0).length = 0 := by simp
  rw [hsub]
  rfl

theorem get_one_form_pos {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc : v.count 1 = 1) :
    v.get ⟨firstOneIdx v, by
      have hlen := congrArg List.length (form_of_firstOneIdx hb hc)
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
      omega⟩ = 1 := by
  have hform := form_of_firstOneIdx hb hc
  have hopt : v[firstOneIdx v]? = some 1 := by
    nth_rewrite 1 [hform]
    exact form_one_layer (firstOneIdx v) (v.length - firstOneIdx v - 1)
  rw [List.get_eq_getElem]
  exact (List.getElem?_eq_some_iff.mp hopt).2

theorem wordLe_one_to_two_first {u v : List Nat}
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hcu : u.count 1 = 1) (hcv : v.count 1 = 2)
    (hz : firstOneIdx u ≤ twoA v)
    (hw : u.length - firstOneIdx u - 1 ≤ v.length - 1 - twoA v) :
    WordLe u v := by
  classical
  have hfu := form_of_firstOneIdx hbu hcu
  rw [hfu]
  have hlenv : twoA v < v.length := by
    have hlen := length_of_count_two_form hbv hcv; omega
  have hgetv : v.get ⟨twoA v, hlenv⟩ = 1 := get_first_one_of_count_two hbv hcv
  have hlt : twoA v + (u.length - firstOneIdx u - 1) < v.length := by
    have := hw; omega
  have h := wordLe_zero_one_zero_of_one_at hlenv hgetv hz hlt
  simpa [List.append_assoc] using h

theorem wordLe_one_to_two_second {u v : List Nat}
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hcu : u.count 1 = 1) (hcv : v.count 1 = 2)
    (hz : firstOneIdx u ≤ twoA v + twoB v + 1)
    (hw : u.length - firstOneIdx u - 1 ≤ twoC v) :
    WordLe u v := by
  classical
  have hfu := form_of_firstOneIdx hbu hcu
  rw [hfu]
  have hpos2 : twoA v + twoB v + 1 < v.length := by
    have hlen := length_of_count_two_form hbv hcv; omega
  have hgetv : v.get ⟨twoA v + twoB v + 1, hpos2⟩ = 1 :=
    get_second_one_of_count_two hbv hcv
  have hlt : twoA v + twoB v + 1 + (u.length - firstOneIdx u - 1) < v.length := by
    have hlen := length_of_count_two_form hbv hcv
    omega
  have h := wordLe_zero_one_zero_of_one_at hpos2 hgetv hz hlt
  simpa [List.append_assoc] using h


theorem form_one_bits (z w : Nat) :
    ∀ x ∈ (List.replicate z 0 ++ [1] ++ List.replicate w 0), x = 0 ∨ x = 1 := by
  intro x hx
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem wordLe_one_literal {z w z' w' : Nat} (hz : z ≤ z') (hw : w ≤ w') :
    WordLe (List.replicate z 0 ++ [1] ++ List.replicate w 0)
      (List.replicate z' 0 ++ [1] ++ List.replicate w' 0) := by
  have hA := wordLe_replicate_zero_of_le hz
  have hB := wordLe_replicate_zero_of_le hw
  have hOne : WordLe [1] [1] := WordLe.cons le_rfl (WordLe.nil _)
  have h := WordLe.append_append (WordLe.append_append hA hOne) hB
  simpa only [List.append_assoc] using h

theorem wordLe_one_literal_to_two_first {v : List Nat} {z0 w0 : Nat}
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) (hcv : v.count 1 = 2)
    (hz : z0 ≤ twoA v) (hw : w0 ≤ v.length - 1 - twoA v) :
    WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v := by
  classical
  have hlenv : twoA v < v.length := by
    have hlen := length_of_count_two_form hbv hcv; omega
  have hgetv : v.get ⟨twoA v, hlenv⟩ = 1 := get_first_one_of_count_two hbv hcv
  have hlt : twoA v + w0 < v.length := by omega
  have h := wordLe_zero_one_zero_of_one_at hlenv hgetv hz hlt
  simpa [List.append_assoc] using h

theorem wordLe_one_literal_to_two_second {v : List Nat} {z0 w0 : Nat}
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) (hcv : v.count 1 = 2)
    (hz : z0 ≤ twoA v + twoB v + 1) (hw : w0 ≤ twoC v) :
    WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v := by
  classical
  have hpos2 : twoA v + twoB v + 1 < v.length := by
    have hlen := length_of_count_two_form hbv hcv; omega
  have hgetv : v.get ⟨twoA v + twoB v + 1, hpos2⟩ = 1 :=
    get_second_one_of_count_two hbv hcv
  have hlen := length_of_count_two_form hbv hcv
  have hlt : twoA v + twoB v + 1 + w0 < v.length := by omega
  have h := wordLe_zero_one_zero_of_one_at hpos2 hgetv hz hlt
  simpa [List.append_assoc] using h

theorem twoB_eq_zero_of_avoid101 {v : List Nat}
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) (hc2 : v.count 1 = 2)
    (havoid : ¬ WordLe [1,0,1] v) : twoB v = 0 := by
  classical
  by_contra hne
  have hBpos : 0 < twoB v := by omega
  have hp : twoA v < v.length := by
    have hlen := length_of_count_two_form hbv hc2; omega
  have hq : twoA v + twoB v + 1 < v.length := by
    have hlen := length_of_count_two_form hbv hc2; omega
  have hgap : twoA v + 1 < twoA v + twoB v + 1 := by omega
  have hgetp : v.get ⟨twoA v, hp⟩ = 1 := get_first_one_of_count_two hbv hc2
  have hgetq : v.get ⟨twoA v + twoB v + 1, hq⟩ = 1 :=
    get_second_one_of_count_two hbv hc2
  exact havoid (wordLe_101_of_two_ones_gap hgap hgetp hgetq)

theorem cover101_two {v : List Nat} {z0 w0 : Nat}
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) (hc2 : v.count 1 = 2)
    (havoid101 : ¬ WordLe [1,0,1] v)
    (havoidFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v) :
    (twoA v + 2 ≤ z0) ∨ (twoC v + 2 ≤ w0) ∨
      (twoA v + 1 = z0 ∧ twoC v ≤ w0 - 1) := by
  classical
  have hB0 : twoB v = 0 := twoB_eq_zero_of_avoid101 hbv hc2 havoid101
  by_cases hA : twoA v + 2 ≤ z0
  · exact Or.inl hA
  · by_cases hC : twoC v + 2 ≤ w0
    · exact Or.inr (Or.inl hC)
    · right; right
      have hlen := length_of_count_two_form hbv hc2
      have hA_le : z0 ≤ twoA v + 1 := by omega
      have hC_le : w0 ≤ twoC v + 1 := by omega
      have hnot_embed1 : ¬ (z0 ≤ twoA v ∧ w0 ≤ twoC v + 1) := by
        intro h
        apply havoidFirst
        apply wordLe_one_literal_to_two_first hbv hc2 h.1
        omega
      have hnot_embed2 : ¬ (z0 ≤ twoA v + twoB v + 1 ∧ w0 ≤ twoC v) := by
        intro h
        apply havoidFirst
        exact wordLe_one_literal_to_two_second hbv hc2 h.1 h.2
      have hCbound : twoC v ≤ w0 - 1 := by
        have hZle : z0 ≤ twoA v + twoB v + 1 := by omega
        by_contra hCge
        have hw : w0 ≤ twoC v := by omega
        exact hnot_embed2 ⟨hZle, hw⟩
      have hAbound : twoA v ≤ z0 - 1 := by
        by_contra hAge
        have hz : z0 ≤ twoA v := by omega
        exact hnot_embed1 ⟨hz, hC_le⟩
      have hAeq : twoA v + 1 = z0 := by omega
      exact ⟨hAeq, hCbound⟩


theorem wordLe_one_literal_to_one {v : List Nat} {z0 w0 : Nat}
    (hbv : ∀ x ∈ v, x = 0 ∨ x = 1) (hcv : v.count 1 = 1)
    (hz : z0 ≤ firstOneIdx v)
    (hw : w0 ≤ v.length - firstOneIdx v - 1) :
    WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v := by
  rw [form_of_firstOneIdx hbv hcv]
  exact wordLe_one_literal hz hw

noncomputable def tag101 (z0 w0 : Nat) (v : List Nat) : Nat :=
  if v.count 1 = 0 then 36
  else if v.count 1 = 1 then
    let z := firstOneIdx v
    let w := v.length - z - 1
    if z < z0 then z else z0 + w
  else
    let A := twoA v
    let C := twoC v
    let s := z0 + w0
    if A + 2 ≤ z0 then s + A
    else if C + 2 ≤ w0 then s + (z0 - 1) + C
    else s + (z0 - 1) + (w0 - 1)

noncomputable def level101 (z0 w0 : Nat) (v : List Nat) : Nat :=
  if v.count 1 = 0 then v.length
  else if v.count 1 = 1 then
    let z := firstOneIdx v
    let w := v.length - z - 1
    if z < z0 then w else z - z0
  else
    let A := twoA v
    let C := twoC v
    if A + 2 ≤ z0 then C
    else if C + 2 ≤ w0 then A
    else C


theorem count_le_two_of_avoid101 {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hav : ¬ WordLe [1,0,1] v) :
    v.count 1 ≤ 2 := by
  by_contra hn
  exact hav (wordLe_101_of_count_ge_three hb (by omega))

theorem tag101_lt {z0 w0 : Nat} {v : List Nat}
    (hsz : z0 + w0 ≤ 18)
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hc2 : v.count 1 ≤ 2)
    (hav101 : ¬ WordLe [1,0,1] v)
    (havFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v) :
    tag101 z0 w0 v < 37 := by
  classical
  unfold tag101
  by_cases h0 : v.count 1 = 0
  · simp [h0]
  · rw [if_neg h0]
    by_cases h1 : v.count 1 = 1
    · rw [if_pos h1]
      dsimp only
      by_cases hz : firstOneIdx v < z0
      · rw [if_pos hz]
        omega
      · rw [if_neg hz]
        have hnotw : ¬ w0 ≤ v.length - firstOneIdx v - 1 := by
          intro hwle
          exact havFirst (wordLe_one_literal_to_one hb h1 (by omega) hwle)
        omega
    · rw [if_neg h1]
      have hc : v.count 1 = 2 := by omega
      dsimp only
      let A := twoA v
      let C := twoC v
      let s := z0 + w0
      by_cases hA : A + 2 ≤ z0
      · rw [if_pos hA]
        have hle : s + A ≤ 36 := by
          dsimp [s, A] at hA ⊢
          omega
        omega
      · rw [if_neg hA]
        by_cases hC : C + 2 ≤ w0
        · rw [if_pos hC]
          have hle : s + (z0 - 1) + C ≤ 36 := by
            dsimp [s, C] at hC ⊢
            omega
          omega
        · rw [if_neg hC]
          have hle : s + (z0 - 1) + (w0 - 1) ≤ 36 := by
            dsimp [s] at hsz ⊢
            have hsub : (z0 - 1) + (w0 - 1) ≤ z0 + w0 - 1 := by omega
            omega
          omega

theorem level101_le_length {z0 w0 : Nat} {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc2 : v.count 1 ≤ 2) :
    level101 z0 w0 v ≤ v.length := by
  classical
  unfold level101
  by_cases h0 : v.count 1 = 0
  · simp [h0]
  · rw [if_neg h0]
    by_cases h1 : v.count 1 = 1
    · rw [if_pos h1]
      dsimp only
      by_cases hz : firstOneIdx v < z0
      · rw [if_pos hz]
        have hform := form_of_firstOneIdx hb h1
        have hlen := congrArg List.length hform
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
        omega
      · rw [if_neg hz]
        have hpos : firstOneIdx v < v.length := by
          have hform := form_of_firstOneIdx hb h1
          have hlen := congrArg List.length hform
          simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
          omega
        omega
    · rw [if_neg h1]
      have hc : v.count 1 = 2 := by omega
      dsimp only
      let A := twoA v
      let C := twoC v
      have hlen := length_of_count_two_form hb hc
      by_cases hA : A + 2 ≤ z0
      · rw [if_pos hA]
        omega
      · rw [if_neg hA]
        by_cases hC : C + 2 ≤ w0
        · rw [if_pos hC]
          omega
        · rw [if_neg hC]
          omega


theorem tag101_pos_lt36 {z0 w0 : Nat} {v : List Nat}
    (hsz : z0 + w0 ≤ 18)
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hc2 : v.count 1 ≤ 2)
    (hav101 : ¬ WordLe [1,0,1] v)
    (havFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v)
    (hpos : (0 : Nat) < v.count 1) :
    tag101 z0 w0 v < 36 := by
  classical
  unfold tag101
  have h0 : v.count 1 ≠ 0 := by omega
  rw [if_neg h0]
  by_cases h1 : v.count 1 = 1
  · rw [if_pos h1]
    dsimp only
    by_cases hz : firstOneIdx v < z0
    · rw [if_pos hz]
      omega
    · rw [if_neg hz]
      have hnotw : ¬ w0 ≤ v.length - firstOneIdx v - 1 := by
        intro hwle
        exact havFirst (wordLe_one_literal_to_one hb h1 (by omega) hwle)
      omega
  · rw [if_neg h1]
    have hc : v.count 1 = 2 := by omega
    dsimp only
    let A := twoA v
    let C := twoC v
    let s := z0 + w0
    by_cases hA : A + 2 ≤ z0
    · rw [if_pos hA]
      have hle : s + A ≤ 35 := by dsimp [s, A] at hA ⊢; omega
      omega
    · rw [if_neg hA]
      by_cases hC : C + 2 ≤ w0
      · rw [if_pos hC]
        have hle : s + (z0 - 1) + C ≤ 35 := by dsimp [s, C] at hC ⊢; omega
        omega
      · rw [if_neg hC]
        have hle : s + (z0 - 1) + (w0 - 1) ≤ 35 := by
          dsimp [s] at hsz ⊢
          have hsub : (z0 - 1) + (w0 - 1) ≤ z0 + w0 - 1 := by omega
          omega
        omega

theorem tag101_count_one_lt_s {z0 w0 : Nat} {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hv1 : v.count 1 = 1)
    (havFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v) :
    tag101 z0 w0 v < z0 + w0 := by
  classical
  unfold tag101
  have h0 : v.count 1 ≠ 0 := by omega
  rw [if_neg h0, if_pos hv1]
  dsimp only
  by_cases hz : firstOneIdx v < z0
  · rw [if_pos hz]; omega
  · rw [if_neg hz]
    have hnotw : ¬ w0 ≤ v.length - firstOneIdx v - 1 := by
      intro hwle
      exact havFirst (wordLe_one_literal_to_one hb hv1 (by omega) hwle)
    omega

theorem tag101_count_two_ge_s {z0 w0 : Nat} {v : List Nat}
    (hv2 : v.count 1 = 2) :
    z0 + w0 ≤ tag101 z0 w0 v := by
  classical
  unfold tag101
  have h0 : v.count 1 ≠ 0 := by omega
  have h1 : v.count 1 ≠ 1 := by omega
  rw [if_neg h0, if_neg h1]
  dsimp only
  split_ifs <;> omega


end RootedTree
end WeakTree3
