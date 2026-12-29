import Graham.RUP

namespace Graham

def vertexOfNat (n : ℕ) : Vertex 5 := fun i => n.testBit i.val

def semanticKey (mask : ℕ) (pairs : List (ℕ × ℕ)) (i : ℕ) : EdgeKey :=
  let p := pairs.getD (i-1) (0,0)
  key5 mask (vertexOfNat p.1) (vertexOfNat p.2)

def rectangleEdges (a b c d : Vertex 5) : List (Vertex 5 × Vertex 5) :=
  [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)]

inductive SemanticWitness where
  | base (i : Fin 13)
  | rect (a b c d : ℕ)
  deriving Inhabited

def WitnessValid (b : BaseData) (pairs : List (ℕ × ℕ)) (c : Clause) :
    SemanticWitness → Prop
  | .base i =>
      c.length = 1 ∧
      semanticKey b.compareMask pairs (c.getD 0 (0,false)).1 =
        .internal (baseDirs.getD i.val 0) ∧
      (c.getD 0 (0,false)).2 = baseBit b.g i.val
  | .rect a d e f =>
      Rect (vertexOfNat a) (vertexOfNat d) (vertexOfNat e) (vertexOfNat f) ∧
      (∀ l ∈ c, l.2 = (c.getD 0 (0,false)).2) ∧
      ∀ z ∈ rectangleEdges (vertexOfNat a) (vertexOfNat d) (vertexOfNat e) (vertexOfNat f),
        ∃ l ∈ c, semanticKey b.compareMask pairs l.1 = key5 b.compareMask z.1 z.2

instance rectDecidable {n : ℕ} (a b c d : Vertex n) : Decidable (Rect a b c d) := by
  unfold Rect
  infer_instance

instance witnessValidDecidable (b : BaseData) (p : List (ℕ × ℕ))
    (c : Clause) (w : SemanticWitness) : Decidable (WitnessValid b p c w) := by
  cases w <;> unfold WitnessValid <;> infer_instance

def SemanticValid (b : BaseData) (pairs : List (ℕ × ℕ))
    (ws : List SemanticWitness) : Prop :=
  (∀ j : Fin b.formula.length, WitnessValid b pairs (b.formula.get j) (ws.getD j.val default)) ∧
  (∀ i : Fin 27, semanticKey b.compareMask pairs (b.horizontal0.getD i.val 0) =
    .horizontal (tailDirs.getD i.val 0) false) ∧
  (∀ i : Fin 27, semanticKey b.compareMask pairs (b.horizontal1.getD i.val 0) =
    .horizontal (tailDirs.getD i.val 0) true) ∧
  (∀ c ∈ b.formula, ∀ l ∈ c, l.1 ≤ b.nVars) ∧
  (∀ i : Fin 27, b.horizontal0.getD i.val 0 ≤ b.nVars ∧
                   b.horizontal1.getD i.val 0 ≤ b.nVars)

instance semanticValidDecidable (b : BaseData) (p : List (ℕ × ℕ))
    (ws : List SemanticWitness) : Decidable (SemanticValid b p ws) := by
  unfold SemanticValid
  infer_instance

theorem corresponds_of_semantic {b : BaseData} {pairs : List (ℕ × ℕ)}
    {ws : List SemanticWitness} (h : SemanticValid b pairs ws) : Corresponds b := by
  classical
  obtain ⟨hv,h0,h1,hb,hh⟩ := h
  refine ⟨hb, fun i => (hh i).1, fun i => (hh i).2, ?_⟩
  intro f hf
  let σ : ℕ → Bool := fun i => f (semanticKey b.compareMask pairs i)
  have hs : Sat σ b.formula := by
    intro c hc
    obtain ⟨j,hj⟩ := List.get_of_mem hc
    have hw := hv j
    rw [hj] at hw
    cases hwit : ws.getD j.val default with
    | base i =>
      rw [hwit] at hw
      obtain ⟨hlen,hkey,hbit⟩ := hw
      have he : c = [c.getD 0 (0,false)] := by
        cases c with
        | nil => simp at hlen
        | cons l ls =>
          have : ls = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
          subst ls
          rfl
      refine ⟨c.getD 0 (0,false), ?_, ?_⟩
      · rw [he]; simp
      · change f (semanticKey b.compareMask pairs (c.getD 0 (0,false)).1) = _
        rw [hkey, hf.1 i, hbit]
    | rect a d e z =>
      rw [hwit] at hw
      obtain ⟨hr,hsg,hcover⟩ := hw
      by_contra hn
      have hnot : ∀ l ∈ c, σ l.1 = !l.2 := by
        intro l hl
        have hn' : σ l.1 ≠ l.2 := fun he => hn ⟨l,hl,he⟩
        cases hs' : σ l.1 <;> cases hl' : l.2 <;> simp_all
      have hcol : ∀ z' ∈ rectangleEdges (vertexOfNat a) (vertexOfNat d)
            (vertexOfNat e) (vertexOfNat z),
          color5 b.compareMask f z'.1 z'.2 = !(c.getD 0 (0,false)).2 := by
        intro z' hz'
        obtain ⟨l,hl,hk⟩ := hcover z' hz'
        have := hnot l hl
        simpa only [σ, hk, hsg l hl, color5] using this
      apply hf.2 _ _ _ _ hr
      have hAB := hcol (vertexOfNat a,vertexOfNat d) (by simp [rectangleEdges])
      have hAC := hcol (vertexOfNat a,vertexOfNat e) (by simp [rectangleEdges])
      have hAD := hcol (vertexOfNat a,vertexOfNat z) (by simp [rectangleEdges])
      have hBC := hcol (vertexOfNat d,vertexOfNat e) (by simp [rectangleEdges])
      have hBD := hcol (vertexOfNat d,vertexOfNat z) (by simp [rectangleEdges])
      have hCD := hcol (vertexOfNat e,vertexOfNat z) (by simp [rectangleEdges])
      exact ⟨hAB.trans hAC.symm, hAB.trans hAD.symm, hAB.trans hBC.symm,
        hAB.trans hBD.symm, hAB.trans hCD.symm⟩
  refine ⟨σ, hs, ?_⟩
  intro j
  exact ⟨congrArg f (h0 j), congrArg f (h1 j)⟩

end Graham
