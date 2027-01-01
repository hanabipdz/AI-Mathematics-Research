import GrahamR.Blocks
import Graham.ProfileExtraction
import Graham.InternalTables

namespace GrahamR
set_option maxHeartbeats 8000000

theorem bool_sum_map (f : Bool → ℤ) (a b c d : Bool)
    (h : bitZ a + bitZ b = bitZ c + bitZ d) :
    f a + f b = f c + f d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bitZ] <;> omega

theorem quadBal_bool (f : Bool → Fin 4) (a b c d : Bool)
    (h : bitZ a + bitZ b = bitZ c + bitZ d) :
    QuadBal (f a) (f b) (f c) (f d) := by
  intro i
  exact bool_sum_map (fun t => bitZ (quadBits (f t) i)) _ _ _ _ h

abbrev TailPick := Fin 3 → Bool → Fin 4

def pickedPoint {p : ℕ} (v : TailPick) (x : Vertex p) (t : Graham.Tail) :
    BlockPoint p := (x, v 0 (t 0), v 1 (t 1), v 2 (t 2))

theorem pickedPoint_injective {p : ℕ} (v : TailPick)
    (hv : ∀ i, Function.Injective (v i)) :
    Function.Injective (fun z : Vertex p × Graham.Tail => pickedPoint v z.1 z.2) := by
  intro a b h
  apply Prod.ext
  · exact congrArg (fun z : BlockPoint p => z.1) h
  · funext i
    fin_cases i
    · exact hv 0 (congrArg (fun z : BlockPoint p => z.2.1) h)
    · exact hv 1 (congrArg (fun z : BlockPoint p => z.2.2.1) h)
    · exact hv 2 (congrArg (fun z : BlockPoint p => z.2.2.2) h)

theorem pickedPoint_balance {p : ℕ} (v : TailPick)
    {a b c d : Vertex p × Graham.Tail}
    (hp : Balance a.1 b.1 c.1 d.1)
    (ht : ∀ i, bitZ (a.2 i) + bitZ (b.2 i) = bitZ (c.2 i) + bitZ (d.2 i)) :
    BlockBalance (pickedPoint v a.1 a.2) (pickedPoint v b.1 b.2)
      (pickedPoint v c.1 c.2) (pickedPoint v d.1 d.2) :=
  ⟨hp, quadBal_bool (v 0) _ _ _ _ (ht 0),
    quadBal_bool (v 1) _ _ _ _ (ht 1), quadBal_bool (v 2) _ _ _ _ (ht 2)⟩

/-- An actual three-axis cube embedded in the original binary coordinates. -/
structure TailEmbedding (p n : ℕ) where
  point : Vertex p → Graham.Tail → Vertex n
  inj : Function.Injective (fun z : Vertex p × Graham.Tail => point z.1 z.2)
  rect : ∀ a b c d : Vertex p × Graham.Tail,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Balance a.1 b.1 c.1 d.1 →
    (∀ i, bitZ (a.2 i) + bitZ (b.2 i) = bitZ (c.2 i) + bitZ (d.2 i)) →
    Rect (point a.1 a.2) (point b.1 b.2) (point c.1 c.2) (point d.1 d.2)

def selectedEmbedding {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (hr₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (hr₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (hr₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (q : TailPick) (hq : ∀ i, Function.Injective (q i)) :
    TailEmbedding p (((p+l₀)+l₁)+l₂) where
  point x t := pack u v w (pickedPoint q x t)
  inj := (pack_injective (p := p) hu hv hw).comp (pickedPoint_injective q hq)
  rect a b c d hab hac had hbc hbd hcd hp ht :=
    pack_rect hu hv hw hr₀ hr₁ hr₂
      ((pickedPoint_injective q hq).ne hab) ((pickedPoint_injective q hq).ne hac)
      ((pickedPoint_injective q hq).ne had) ((pickedPoint_injective q hq).ne hbc)
      ((pickedPoint_injective q hq).ne hbd) ((pickedPoint_injective q hq).ne hcd)
      (pickedPoint_balance q hp ht)

def TailEmbedding.Stable {p n : ℕ} (E : TailEmbedding p n)
    (χ : Vertex n → Vertex n → Bool) : Prop :=
  ∀ x y a b c d, Graham.diff a b = Graham.diff c d →
    χ (E.point x a) (E.point y b) = χ (E.point x c) (E.point y d)

theorem bool_diff_aligned (a b c d : Bool)
    (h : bitZ b - bitZ a = bitZ d - bitZ c) :
    Aligned a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Aligned, bitZ]

theorem selectedEmbedding_stable {p l₀ l₁ l₂ : ℕ}
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (hr₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (hr₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (hr₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (hs : ∀ (x y : Vertex p) a₀ b₀ a₁ b₁ a₂ b₂ a₀' b₀' a₁' b₁' a₂' b₂',
      Aligned a₀ b₀ a₀' b₀' → Aligned a₁ b₁ a₁' b₁' → Aligned a₂ b₂ a₂' b₂' →
      χ (pack u v w (x,a₀,a₁,a₂)) (pack u v w (y,b₀,b₁,b₂)) =
      χ (pack u v w (x,a₀',a₁',a₂')) (pack u v w (y,b₀',b₁',b₂')))
    (q : TailPick) (hq : ∀ i, Function.Injective (q i)) :
    (selectedEmbedding u v w hu hv hw hr₀ hr₁ hr₂ q hq).Stable χ := by
  intro x y a b c d h
  have hh (i : Fin 3) : Aligned (q i (a i)) (q i (b i)) (q i (c i)) (q i (d i)) := by
    rcases bool_diff_aligned _ _ _ _ (congrFun h i) with h'|h'
    · exact Or.inl ⟨congrArg (q i) h'.1, congrArg (q i) h'.2⟩
    · exact Or.inr ⟨congrArg (q i) h'.1, congrArg (q i) h'.2⟩
  exact hs x y _ _ _ _ _ _ _ _ _ _ _ _ (hh 0) (hh 1) (hh 2)

def layerPoint {p : ℕ} (x y : Vertex p) (a : Vertex 4) :
    Vertex p × Graham.Tail :=
  (if a 3 then y else x, Graham.tailOf (by decide : 3 ≤ 4) a)

private theorem bool_if_injective {α : Type*} {x y : α} (h : x ≠ y) :
    Function.Injective (fun b : Bool => if b then y else x) := by
  intro a b he
  cases a <;> cases b <;> simp_all

theorem layerPoint_injective {p : ℕ} {x y : Vertex p} (hxy : x ≠ y) :
    Function.Injective (layerPoint x y) := by
  intro a b h
  have ht := congrArg Prod.snd h
  have hp := congrArg Prod.fst h
  have he : a 3 = b 3 := bool_if_injective hxy hp
  change Graham.tailOf (by decide : 3 ≤ 4) a = Graham.tailOf (by decide : 3 ≤ 4) b at ht
  rw [← Graham.layerVertex_eta a, ← Graham.layerVertex_eta b, ht, he]

theorem layerPoint_rect {p : ℕ} (x y : Vertex p) {a b c d : Vertex 4}
    (hr : Rect a b c d) :
    Balance (layerPoint x y a).1 (layerPoint x y b).1
      (layerPoint x y c).1 (layerPoint x y d).1 ∧
    ∀ i, bitZ ((layerPoint x y a).2 i) + bitZ ((layerPoint x y b).2 i) =
      bitZ ((layerPoint x y c).2 i) + bitZ ((layerPoint x y d).2 i) := by
  constructor
  · intro i
    exact bool_sum_map (fun t => bitZ ((if t then y else x) i)) _ _ _ _
      (hr.2.2.2.2.2.2 3)
  · intro i
    exact hr.2.2.2.2.2.2 ⟨i.val, by omega⟩

def TailEmbedding.layer {p n : ℕ} (E : TailEmbedding p n) (x y : Vertex p)
    (a : Vertex 4) : Vertex n :=
  E.point (layerPoint x y a).1 (layerPoint x y a).2

theorem TailEmbedding.layer_rect {p n : ℕ} (E : TailEmbedding p n)
    {x y : Vertex p} (hxy : x ≠ y) {a b c d : Vertex 4} (hr : Rect a b c d) :
    Rect (E.layer x y a) (E.layer x y b) (E.layer x y c) (E.layer x y d) := by
  have hi := layerPoint_injective hxy
  exact E.rect _ _ _ _ (hi.ne hr.1) (hi.ne hr.2.1) (hi.ne hr.2.2.1)
    (hi.ne hr.2.2.2.1) (hi.ne hr.2.2.2.2.1) (hi.ne hr.2.2.2.2.2.1)
    (layerPoint_rect x y hr).1 (layerPoint_rect x y hr).2

theorem TailEmbedding.layer_vertex {p n : ℕ} (E : TailEmbedding p n)
    (x y : Vertex p) (u : Graham.Tail) (b : Bool) :
    E.layer x y (Graham.layerVertex u b) = E.point (if b then y else x) u := by
  have hb : Graham.layerVertex u b 3 = b := rfl
  simp only [TailEmbedding.layer, layerPoint, Graham.layerVertex_tail, hb]

theorem TailEmbedding.layer_good {p n : ℕ} (E : TailEmbedding p n)
    (χ : Vertex n → Vertex n → Bool) (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hst : E.Stable χ) {x y : Vertex p} (hxy : x ≠ y) (g : ℕ)
    (hb : ∀ a b : Vertex 4, a 3 = b 3 → a ≠ b →
      χ (E.layer x y a) (E.layer x y b) =
      Graham.baseColor g (Graham.diff (Graham.tailOf (by decide : 3 ≤ 4) a)
        (Graham.tailOf (by decide : 3 ≤ 4) b))) :
    Graham.GoodProfile g (Graham.extractedProfile χ (E.layer x y)) := by
  apply Graham.goodProfile_extracted g χ _ hs hn
    (fun _ _ _ _ hr => E.layer_rect hxy hr) hb
  intro u v u' v' h
  simpa only [TailEmbedding.layer_vertex, Bool.false_eq_true, ↓reduceIte] using
    hst x y u v u' v' h

end GrahamR
