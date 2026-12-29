import UV.RelativisticFlightVacuumVariance
import UV.RelativisticFlightVacuumMixed

/-! The combined Wilson and Fourier increment is quadratic after squaring and averaging, with no restriction on the electric charge. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)

theorem one_norm {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} {v:Lp ℂ 2 μ} :
    (∫ x,‖v x‖^2 ∂μ)=‖v‖^2:=by
  have e:=congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) v v)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)] at e
  simpa only [←norm_sq_eq_re_inner] using e.symm

def errorBudget (e t:ℝ) (k:Counts) (p:Site):=2*e^2*(mixedBudget k*fieldBudget M t)+2*‖M.momentum p‖^2
theorem errorBudget_nn (e t:ℝ) (k:Counts) (p:Site):
    0≤errorBudget M e t k p:=by
  have a:=budget_nn k
  have b:=fieldBudget_nn M t
  unfold errorBudget;positivity

variable (e:ℝ) (r:ℝ) (z x:Spatial) (p:Site)
def defect (w:Waves):=1-phase M e r z x w*M.placeWave p z

theorem defect_bound (w:Waves):‖defect M e r z x p w‖^2≤
    2*e^2*‖chord M (liftRadius M r z) (segment M x z) w‖^2+2*‖M.momentum p‖^2*‖z‖^2:=by
  let c:=chord M (liftRadius M r z) (segment M x z) w
  let t:=inner ℝ (M.momentum p) z
  have d:|t|≤‖M.momentum p‖*‖z‖:=by
    rw [←Real.norm_eq_abs];exact norm_inner_le_norm ..
  change ‖(1:ℂ)-Periodic.unit (e*c)*Periodic.unit t‖^2≤_
  rw [←Periodic.unit_add,norm_sub_rev]
  apply (pow_le_pow_left₀ (norm_nonneg _) (Periodic.unit_lip _) 2).trans
  rw [sq_abs,Real.norm_eq_abs,sq_abs]
  have a:=pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs,mul_pow] at a
  change (e*c+t)^2≤2*e^2*c^2+2*‖M.momentum p‖^2*‖z‖^2
  linarith only [a,sq_nonneg (e*c-t)]

theorem averaged (k:Counts) {t:ℝ} (l:radius M t≤radius M r):
    (∫ w,‖defect M e r z x p w‖^2*‖osc k w‖^2 ∂noise)≤errorBudget M e t k p*‖z‖^2:=by
  let a:=segment M x z
  let u:=liftRadius M r z
  have i:=mixed_int M k u a
  have j:=(Lp.memLp (osc k)).norm.integrable_sq
  refine (integral_mono_of_nonneg (.of_forall fun _=>by positivity)
    ((i.const_mul (2*e^2)).add (j.const_mul (2*‖M.momentum p‖^2*‖z‖^2))) ?_).trans ?_
  · filter_upwards with w
    simp only [Pi.add_apply]
    convert mul_le_mul_of_nonneg_right (defect_bound M e r z x p w) (sq_nonneg ‖osc k w‖) using 1
    unfold u a
    ring
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul,one_norm,
    show ‖osc k‖=1 from (Oscillator.basis MaxwellMode).orthonormal.norm_eq_one _]
  have b:=(mixed_bound M k u a).trans
    (mul_le_mul_of_nonneg_left (variance M t r l z x) (budget_nn k))
  unfold errorBudget
  unfold a u at *
  linarith only [mul_le_mul_of_nonneg_left b (by positivity:0≤2*e^2)]

end UV.WilsonForm.FlightVacuum
