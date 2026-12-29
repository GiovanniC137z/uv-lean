import UV.OpticalEndpointFormPenalty

/-! The angular potential is retained at its full coefficient. Only half of the matter mass is spent on the interaction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band

open UV.OpticalMoment UV.SlabPhoton
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}

theorem matter_floor (r:ℝ) (hr:r∈interval) (x:Occupied n):
    M.m*number x+Band.angular d j r*‖embed _ x‖^2≤
      (diagonalBlock M d j e n r x x).re:=by
  have a:=number_le (maxwell_nn M) M.m x
  have k:=((poisson M e).regular translateMode signedUnit (Γ:=Counts) unit_le).2.2.2 r hr x
  rw [diagonalBlock,base,Complex.add_re,Complex.add_re,Complex.re_ofReal_mul]
  apply add_le_add a
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact le_add_of_nonneg_right k

def barrier (d:Chart) (j:ℤ) (s D r:ℝ):=Band.angular d j r-D*r^(-s)
theorem actual_floor (s:M.E.detPower<2) {u:SpinFrame n} (h:unitFrame u):
    ∃ D:ℝ,0≤D ∧ Floor (embed _) (diagonalBlock M d j e n)
      (offBlock M s e h) (barrier d j M.E.detPower D):=by
  let K:=physicalLink M s e h
  let G:=Oscillator.basis UV.ThermalPair.MaxwellMode
  have t:=K.nn
  have m:=M.hm
  refine ⟨2*(1/M.m*K.C),by positivity,fun r hr x=>?_⟩
  have b:=K.interaction_bound G (species_inj false) (species_inj true) x x M.hm hr
  rw [show K.s=M.E.detPower from rfl] at b
  have v:-(offBlock M s e h r x x).re≤_:=
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans b
  unfold barrier
  linarith only [matter_floor M d j e r hr x,v,mul_nonneg m.le (number_nonneg x)]

end Decay

end UV.WilsonForm
