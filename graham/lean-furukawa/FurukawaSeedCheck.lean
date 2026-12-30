import Graham.FurukawaSeedData

namespace GrahamFurukawa
open Graham

def seedWord (n : ℕ) : Word 6 := fun i => n.testBit i.val

def seedRep (i : ℕ) : Word 6 × Word 6 :=
  let p := seedReps[i]?.getD (0, 0)
  (seedWord p.1, seedWord p.2)

def rowA (r : SeedRow) := seedWord r.a
def rowB (r : SeedRow) := seedWord r.b
def rowC (r : SeedRow) := seedWord r.c
def rowD (r : SeedRow) := seedWord r.d

def RowOK (r : SeedRow) : Prop :=
  Rect (rowA r) (rowD r) (rowB r) (rowC r) ∧
  SameDirection (rowA r) (rowB r) (seedRep r.i).1 (seedRep r.i).2 ∧
  SameDirection (rowA r) (rowC r) (seedRep r.j).1 (seedRep r.j).2 ∧
  SameDirection (rowA r) (rowD r) (seedRep r.k).1 (seedRep r.k).2 ∧
  SameDirection (rowB r) (rowC r) (seedRep r.l).1 (seedRep r.l).2 ∧
  SameDirection (rowB r) (rowD r) (seedRep r.j).1 (seedRep r.j).2 ∧
  SameDirection (rowC r) (rowD r) (seedRep r.i).1 (seedRep r.i).2

instance (r : SeedRow) : Decidable (RowOK r) := by
  unfold RowOK Rect SameDirection direction
  infer_instance

theorem seed_rows_ok : ∀ r ∈ seedRows, RowOK r := by
  native_decide

def seedColour (c : VectorColor) (i : ℕ) : Bool :=
  vectorColor c (seedRep i).1 (seedRep i).2

theorem row_mono {c : VectorColor} (hc : EvenColor c) (r : SeedRow)
    (hr : RowOK r)
    (hi : seedColour c r.i = seedColour c r.j)
    (hj : seedColour c r.i = seedColour c r.k)
    (hk : seedColour c r.i = seedColour c r.l) :
    HasMonoRect (vectorColor c) := by
  have hab := vectorColor_same hc _ _ _ _ hr.2.1
  have hac := vectorColor_same hc _ _ _ _ hr.2.2.1
  have had := vectorColor_same hc _ _ _ _ hr.2.2.2.1
  have hbc := vectorColor_same hc _ _ _ _ hr.2.2.2.2.1
  have hbd := vectorColor_same hc _ _ _ _ hr.2.2.2.2.2.1
  have hcd := vectorColor_same hc _ _ _ _ hr.2.2.2.2.2.2
  have hdb := (vectorColor_sym hc (rowD r) (rowB r)).trans hbd
  have hdc := (vectorColor_sym hc (rowD r) (rowC r)).trans hcd
  refine ⟨rowA r, rowD r, rowB r, rowC r, hr.1, ?_⟩
  unfold Mono
  change _ = _ at hab
  unfold seedColour at hi hj hk
  exact ⟨had.trans (hj.symm.trans hab.symm),
    had.trans (hj.symm.trans (hi.trans hac.symm)),
    had.trans (hj.symm.trans (hi.trans (hdb.symm))),
    had.trans (hj.symm.trans hdc.symm),
    had.trans (hj.symm.trans hk) |>.trans hbc.symm⟩

theorem row_not_mono {c : VectorColor} (hc : EvenColor c)
    (hn : ¬ HasMonoRect (vectorColor c)) (r : SeedRow) (hr : r ∈ seedRows) :
    ¬ (seedColour c r.i = seedColour c r.j ∧
       seedColour c r.i = seedColour c r.k ∧
       seedColour c r.i = seedColour c r.l) := by
  rintro ⟨hi,hj,hk⟩
  exact hn (row_mono hc r (seed_rows_ok r hr) hi hj hk)

end GrahamFurukawa

#print axioms GrahamFurukawa.row_not_mono
