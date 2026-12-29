import UV.RelativisticFlightVacuumTransport

/-! Integrate the phase loss in the joint spatial, spin and Gaussian norm. The mode and the photon vector both have their exact unit normalizations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)
variable {n:ℕ} (u:SpinFrame n)

variable (e r:ℝ) (z:Spatial) (i:Probe n)
def lossRaw (y:Mesh × Waves):=raw M u i y-shiftedRaw M u e r z i y

theorem loss_ae :
    ⇑(orbital M u i-carried M u e r z i) =ᵐ[dataLaw M] lossRaw M u e r z i:=by
  filter_upwards [Lp.coeFn_sub (orbital M u i) (carried M u e r z i),
    orbital_ae M u i,carried_ae M u e r z i] with y a b c
  rw [a,Pi.sub_apply,b,c];rfl

theorem loss_sq (y:Mesh × Waves):
    ‖lossRaw M u e r z i y‖^2=‖modeVec M u i.1 y.1‖^2*
      (‖defect M e r z y.1.1 i.1.2 y.2‖^2*‖osc i.2 y.2‖^2):=by
  have a:lossRaw M u e r z i y=modeVec M u i.1 y.1*
      (defect M e r z y.1.1 i.1.2 y.2*osc i.2 y.2):=by
    unfold lossRaw raw shiftedRaw defect
    simp only [raw];ring
  rw [a,norm_mul,norm_mul,mul_pow,mul_pow]

theorem loss_bound (h:unitFrame u) {t:ℝ} (l:radius M t≤radius M r):
    ‖orbital M u i-carried M u e r z i‖^2≤errorBudget M e t i.2 i.1.2*‖z‖^2:=by
  let f:=lossRaw M u e r z i
  let v:=orbital M u i-carried M u e r z i
  have a:∀ᵐ y ∂dataLaw M,‖v y‖^2=‖f y‖^2:=(loss_ae M u e r z i).mono fun _ c=>by rw [c]
  have b:Integrable (fun y=>‖f y‖^2) (dataLaw M):=((Lp.memLp v).norm.integrable_sq).congr a
  rw [←one_norm,integral_congr_ae a,integral_prod _ b]
  let B:=errorBudget M e t i.2 i.1.2*‖z‖^2
  refine (integral_mono b.integral_prod_left
    ((Lp.memLp (modeVec M u i.1)).norm.integrable_sq.mul_const B) ?_).trans_eq ?_
  · intro x
    simp only [f,loss_sq,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (averaged M e r z x.1 i.1.2 i.2 l) (sq_nonneg _)
  rw [integral_mul_const,one_norm,(mode_on M u h).norm_eq_one,one_pow,one_mul]

end UV.WilsonForm.FlightVacuum
