import UV.OpticalEndpointFormEliminate

/-! The simultaneous vacuum projection is bounded on the form domain. Against that projection all hopping contributions come from exactly the pair sector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
variable (s:M.E.detPower<2) {u:SpinFrame n} (h:unitFrame u)

theorem blank_repeats (x:C (Occupied n)):blank n (blank n x)=blank n x:=by
  simp only [blank,LinearMap.comp_apply,read_place]

theorem blank_reduces:
    Preserves (blank n) (fun x y=>⟪entrance d n x,entrance d n y⟫) ∧
    Preserves (blank n) (diag M d j e n):=by
  constructor
  · intro x y
    exact (slot_inner d (vac n) (piece (vac n) x) y).trans
      ((inner_conj_symm ..).symm.trans ((congrArg conj (slot_inner d (vac n) (piece (vac n) y) x).symm).trans
        (inner_conj_symm ..)))
  intro x y
  exact (blank_entry M d j e (piece (vac n) x) y).trans
    (((bare_p d j).swap _ _).symm.trans
      ((congrArg conj (blank_entry M d j e (piece (vac n) y) x).symm).trans
        ((diagonal_p M d j e n).swap _ _)))

theorem blank_test (g t:ℝ) (z:C ℂ) (x:C (Occupied n)):
    fieldQ M d j e s h g t (place (vac n) z) x=
    bare d j z (piece (vac n) x)+hop M d e s h g (place (vac n) z) x+
      (t:ℂ)*⟪rad d z,rad d (piece (vac n) x)⟫:=by
  rw [fieldQ,shifted,blank_entry,show entrance d n=joint d (fibres n) from rfl,slot_inner]

theorem blank_pair {g t:ℝ} (x z:C (Occupied n)):
    fieldQ M d j e s h g t (blank n z) x=
    fieldQ M d j e s h g t (blank n z) (blank n x)+
    fieldQ M d j e s h g t (blank n z) (pairs n x):=by
  have b:piece (vac n) (pairs n x)=0:=lost (sector doublet) (by simp [sector,vac,doublet]) _
  simp only [blank,LinearMap.comp_apply]
  rw [blank_test, blank_full,blank_test,b,(positive_tests (bare_p d j).toPairing _).2,
    map_zero (rad d),inner_zero_right,mul_zero,zero_add,add_zero,vacuum_only M d e s h g _ x]
  exact add_right_comm ..

theorem blank_lower (g t:ℝ) (x:C (Occupied n)):
    (β d j+t)*‖entrance d n (blank n x)‖^2≤
    (fieldQ M d j e s h g t (blank n x) x).re-(fieldQ M d j e s h g t (blank n x) (pairs n x)).re:=by
  rw [blank_pair,Complex.add_re,add_sub_cancel_right,blank,LinearMap.comp_apply,
    blank_size,show entrance d n=joint d (fibres n) from rfl,slot_norm,add_mul]
  exact add_le_add ((reference d j).2.lower _) le_rfl

end Lowest

end UV.WilsonForm
