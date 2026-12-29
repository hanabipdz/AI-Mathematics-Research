import Graham.Semantics
import Graham.Data.Raw

namespace Graham

def vertexNat4 (n : ℕ) : Vertex 4 := fun i => n.testBit i.val

def baseRectangles : List (ℕ × ℕ × ℕ × ℕ) := [
  (4,7,6,5),
  (0,3,2,1),
  (2,7,6,3),
  (0,5,4,1),
  (1,7,5,3),
  (0,6,4,2),
  (2,5,6,1),
  (0,7,4,3),
  (4,3,1,6),
  (0,7,5,2),
  (4,3,2,5),
  (0,7,6,1)
]

instance monoDecidable {V : Type*} (χ : V → V → Bool) (a b c d : V) :
    Decidable (Mono χ a b c d) := by unfold Mono; infer_instance

def baseObstruction (g : ℕ) : Bool :=
  baseRectangles.any fun (a,b,c,d) =>
    let A := vertexNat4 a
    let B := vertexNat4 b
    let C := vertexNat4 c
    let D := vertexNat4 d
    decide (Rect A B C D ∧ A 3 = B 3 ∧ A 3 = C 3 ∧ A 3 = D 3 ∧
      Mono (color4 g (fun _ => false)) A B C D)

theorem baseObstruction_sound {g : ℕ} (h : baseObstruction g = true) :
    ∀ x, ¬ GoodProfile g x := by
  intro x hx
  obtain ⟨q,hq,hv⟩ := List.any_eq_true.mp h
  rcases q with ⟨a,b,c,d⟩
  simp only [decide_eq_true_eq] at hv
  obtain ⟨hr,hb,hc,hd,hm⟩ := hv
  have hbc : vertexNat4 b 3 = vertexNat4 c 3 := hb.symm.trans hc
  have hbd : vertexNat4 b 3 = vertexNat4 d 3 := hb.symm.trans hd
  have hcd : vertexNat4 c 3 = vertexNat4 d 3 := hc.symm.trans hd
  apply hx _ _ _ _ hr
  simpa only [Mono, color4, hb, hc, hd, hbc, hbd, hcd, ↓reduceIte] using hm

theorem raw_exhaustive_proved (k : Fin 1024)
    (h : (profiles (1024+k.val)).Nonempty) :
    ∃ a ∈ rawBases, a.code = 1+8*k.val := by
  have hc : ∀ i : Fin 1024,
      (rawBases.any fun a => a.code == 1+8*i.val) = true ∨
      baseObstruction (1024+i.val) = true := by
    native_decide
  rcases hc k with hk|hk
  · obtain ⟨a,ha,he⟩ := List.any_eq_true.mp hk
    exact ⟨a,ha,by simpa using he⟩
  · obtain ⟨x,hx⟩ := h
    have hx' : GoodProfile (1024+k.val) x := by
      classical
      exact (Finset.mem_filter.mp hx).2
    exact (baseObstruction_sound hk x hx').elim

end Graham
