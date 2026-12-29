import Graham.ProfileExtraction
import Graham.TailEmbedding

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

def twoLayerPoint {p : ℕ} (x y : Vertex p) (a : Vertex 4) : Vertex p × Tail :=
  (if a 3 then y else x, tailOf (by decide : 3 ≤ 4) a)

theorem twoLayerPoint_injective {p : ℕ} {x y : Vertex p} (hxy : x ≠ y) :
    Function.Injective (twoLayerPoint x y) := by
  intro a b h
  have ht := congrArg Prod.snd h
  have hp := congrArg Prod.fst h
  have he : a 3 = b 3 := by
    change (if a 3 then y else x) = (if b 3 then y else x) at hp
    cases ha : a 3 <;> cases hb : b 3
    · rfl
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hp
      exact (hxy hp).elim
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hp
      exact (hxy hp.symm).elim
    · rfl
  change tailOf (by decide : 3 ≤ 4) a = tailOf (by decide : 3 ≤ 4) b at ht
  rw [← layerVertex_eta a, ← layerVertex_eta b, ht, he]

def twoLayer {p : ℕ} (co : WordCoordinates p) (s : ChoiceWords p)
    (v : TailPick) (x y : Vertex p) (a : Vertex 4) : Vertex (after p 3) :=
  let z := twoLayerPoint x y a
  co.assemble (tailPoint s v z.1 z.2)

theorem twoLayer_rect {p : ℕ} (co : WordCoordinates p) (s : ChoiceWords p)
    (v : TailPick) (hs : ∀ i, Function.Injective (s i))
    (hv : ∀ i, Function.Injective (v i)) {x y : Vertex p} (hxy : x ≠ y)
    {a b c d : Vertex 4} (hr : Rect a b c d) :
    Rect (twoLayer co s v x y a) (twoLayer co s v x y b)
      (twoLayer co s v x y c) (twoLayer co s v x y d) := by
  have hi := twoLayerPoint_injective hxy
  apply tailPoint_rect hs hv (x := twoLayerPoint x y a)
    (y := twoLayerPoint x y b) (z := twoLayerPoint x y c) (w := twoLayerPoint x y d)
  · exact ⟨hi.ne hr.1, hi.ne hr.2.1, hi.ne hr.2.2.1, hi.ne hr.2.2.2.1,
      hi.ne hr.2.2.2.2.1, hi.ne hr.2.2.2.2.2.1⟩
  · intro i
    exact bool_sum_map (fun t => (if t then y else x) i) _ _ _ _ (hr.2.2.2.2.2.2 3)
  · intro i
    exact hr.2.2.2.2.2.2 ⟨i.val, by omega⟩

theorem twoLayer_layerVertex {p : ℕ} (co : WordCoordinates p)
    (s : ChoiceWords p) (v : TailPick) (x y : Vertex p) (u : Tail) (b : Bool) :
    twoLayer co s v x y (layerVertex u b) =
      co.assemble (tailPoint s v (if b then y else x) u) := by
  have hb : layerVertex u b 3 = b := rfl
  simp only [twoLayer, twoLayerPoint, layerVertex_tail, hb]

theorem twoLayer_cross_stable {p : ℕ} (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (s : ChoiceWords p) (hs : StableWords co χ s) (v : TailPick) (x y : Vertex p)
    (u w u' w' : Tail) (h : diff u w = diff u' w') :
    χ (twoLayer co s v x y (layerVertex u false))
      (twoLayer co s v x y (layerVertex w true)) =
      χ (twoLayer co s v x y (layerVertex u' false))
        (twoLayer co s v x y (layerVertex w' true)) := by
  simpa only [twoLayer_layerVertex, Bool.false_eq_true, ↓reduceIte] using
    tailPoint_stable hs v x y u w u' w' h

theorem goodProfile_twoLayer {p : ℕ} (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (s : ChoiceWords p)
    (hs : StableWords co χ s) (v : TailPick) (hv : ∀ i, Function.Injective (v i))
    (x y : Vertex p) (hxy : x ≠ y) (g : ℕ)
    (hb : ∀ a b : Vertex 4, a 3 = b 3 → a ≠ b →
      χ (twoLayer co s v x y a) (twoLayer co s v x y b) =
        baseColor g (diff (tailOf (by decide : 3 ≤ 4) a) (tailOf (by decide : 3 ≤ 4) b))) :
    GoodProfile g (extractedProfile χ (twoLayer co s v x y)) := by
  exact goodProfile_extracted g χ _ hc hn
    (fun _ _ _ _ hr => twoLayer_rect co s v hs.1 hv hxy hr) hb
    (twoLayer_cross_stable co χ s hs v x y)

end Graham
