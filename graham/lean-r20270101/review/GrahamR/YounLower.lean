import GrahamR.YounOrbit
import GrahamR.GeometricInterface
namespace GrahamR.Youn2026
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem even_L (w : Vertex 13) : dot (L w) w = 0 := by
  rw [← dot_L, even_check]
  rfl

def colour (a b : Vertex 13) : Bool :=
  S (vx a b) ^^ parity (ell (encode (vx a b)).val &&& (encode a).val)

theorem colour_formula (p u : Vertex 13) :
    bit (colour p (vx p u)) = bit (S u) + dot (L u) p := by
  unfold colour
  rw [vx_cancel, bit_xor, dot_L]

theorem colour_symm : SymColor colour := by
  intro a b
  apply bit_inj
  have ha := colour_formula a (vx a b)
  rw [vx_cancel] at ha
  have hba : vx b (vx a b) = a := by rw [vx_comm a b, vx_cancel]
  have hb := colour_formula b (vx a b)
  rw [hba] at hb
  have hd : dot (L (vx a b)) b = dot (L (vx a b)) a := by
    calc
      _ = dot (L (vx a b)) (vx a (vx a b)) := by rw [vx_cancel]
      _ = _ := by rw [dot_vx_right, even_L, add_zero]
  rw [ha, hb, hd]

theorem opposite (p u v : Vertex 13)
    (h : colour p (vx p u) = colour (vx p v) (vx (vx p v) u)) :
    dot (L u) v = 0 := by
  have hh := congrArg bit h
  rw [colour_formula, colour_formula, dot_vx_right] at hh
  have hh' : dot (L u) p + 0 = dot (L u) p + dot (L u) v := by
    simpa only [add_zero] using (add_left_cancel hh)
  exact (add_left_cancel hh').symm

theorem sign_of_colour_eq (p u v : Vertex 13) (hl : L u = L v)
    (h : colour p (vx p u) = colour p (vx p v)) : S u = S v := by
  have hh := congrArg bit h
  rw [colour_formula, colour_formula, hl] at hh
  exact bit_inj (add_right_cancel hh)

theorem no_square (p u v : Vertex 13) (hu : u ≠ vz) (hv : v ≠ vz)
    (hd : ∀ i, (u i && v i) = false) :
    ¬ Mono colour p (vx p u) (vx p v) (vx p (vx u v)) := by
  intro hm
  have h1 : dot (L u) v = 0 := by
    apply opposite p u v
    rw [vx_assoc, vx_comm v u]
    exact hm.2.2.2.2
  have h2 : dot (L v) u = 0 := by
    apply opposite p v u
    rw [vx_assoc]
    exact hm.1.symm.trans hm.2.2.2.1
  have h3 : dot (L (vx u v)) u = 0 := by
    apply opposite p (vx u v) u
    rw [vx_assoc p u (vx u v), vx_cancel]
    exact hm.2.1.symm.trans hm.2.2.1
  have hs1 : L u = L v → S u = S v :=
    fun h => sign_of_colour_eq p u v h hm.1
  have hs2 : L u = L (vx u v) → S u = S (vx u v) :=
    fun h => sign_of_colour_eq p u (vx u v) h hm.2.1
  have hs3 : L v = L (vx u v) → S v = S (vx u v) :=
    fun h => sign_of_colour_eq p v (vx u v) h (hm.1.symm.trans hm.2.1)
  exact good_all u v hu hv hd ⟨h1,h2,h3,hs1,hs2,hs3⟩

private theorem coord_rect (a b c d : Bool)
    (h : bitZ a + bitZ b = bitZ c + bitZ d) :
    ((a ^^ c) && (a ^^ d)) = false ∧ (a ^^ b) = ((a ^^ c) ^^ (a ^^ d)) := by
  have hh : ∀ a b c d : Bool, bitZ a + bitZ b = bitZ c + bitZ d →
      ((a ^^ c) && (a ^^ d)) = false ∧ (a ^^ b) = ((a ^^ c) ^^ (a ^^ d)) := by decide
  exact hh a b c d h

theorem no_rect : ¬ HasMonoRect colour := by
  rintro ⟨a,b,c,d,hr,hm⟩
  let u := vx a c
  let v := vx a d
  have hd : ∀ i, (u i && v i) = false := by
    intro i
    exact (coord_rect _ _ _ _ (hr.2.2.2.2.2.2 i)).1
  have hw : vx u v = vx a b := by
    funext i
    exact (coord_rect _ _ _ _ (hr.2.2.2.2.2.2 i)).2.symm
  have hc : vx a u = c := vx_cancel a c
  have he : vx a v = d := vx_cancel a d
  have hb : vx a (vx u v) = b := by rw [hw, vx_cancel]
  have hu : u ≠ vz := by
    intro h
    have hh := hc
    rw [h, vx_zero] at hh
    exact hr.2.1 hh
  have hv : v ≠ vz := by
    intro h
    have hh := he
    rw [h, vx_zero] at hh
    exact hr.2.2.1 hh
  apply no_square a u v hu hv hd
  rw [hc, he, hb]
  have hs : ∀ x y, colour x y = colour y x := colour_symm
  unfold Mono at *
  grind

theorem not_forces : ¬ Forces 13 := by
  intro hf
  have hp := hf colour colour_symm
  exact no_rect ((monoPlane_iff_monoRect colour_symm).mp hp)

end GrahamR.Youn2026
