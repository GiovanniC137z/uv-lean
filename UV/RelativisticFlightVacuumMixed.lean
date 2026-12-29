import UV.RelativisticFlightVacuumHermite
import UV.RelativisticFlightVacuumGaussian

/-! The photon occupation and the Wilson chord may be correlated. Cauchy–Schwarz retains a full quadratic power of the current norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)

theorem fourth_to_two {Ω E:Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ:Measure Ω} {f:Ω→E} (m:MemLp f 4 μ):MemLp (fun y=>‖f y‖^2) 2 μ:=by
  apply (memLp_two_iff_integrable_sq_norm (f:=fun y=>‖f y‖^2) (m.aestronglyMeasurable.norm.pow (2:ℕ))).mpr
  simp only [Real.norm_of_nonneg (sq_nonneg _),←pow_mul]
  have u:MemLp f (↑(4:ℕ)) μ:=by simpa using m
  exact u.integrable_norm_pow (p:=4) (by norm_num)

def basisFourth (k:Counts):ℝ:=∫ x,‖osc k x‖^4 ∂noise
def mixedBudget (k:Counts):=√(basisFourth k)*√normalFourth
theorem budget_nn (k:Counts):0≤mixedBudget k:=by unfold mixedBudget;positivity

theorem occ_mem (k:Counts):MemLp (fun w=>‖osc k w‖^2) 2 noise:=
  fourth_to_two (by simpa using occ_moments k 4)

theorem mixed_int (k:Counts) (r:ℝ) (a:Address):
    Integrable (fun w=>‖osc k w‖^2*‖chord M r a w‖^2) noise:=
  (occ_mem k).integrable_mul (fourth_to_two (chord_mem M r a))

theorem mixed_bound (k:Counts) (r:ℝ) (a:Address):
    (∫ w,‖osc k w‖^2*‖chord M r a w‖^2 ∂noise)≤mixedBudget k*‖lineVector M r a 0‖^2:=by
  have h:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=noise)
    (f:=fun w=>‖osc k w‖^2) (g:=fun w=>‖chord M r a w‖^2) Real.HolderConjugate.two_two
    (.of_forall fun _=>sq_nonneg _) (.of_forall fun _=>sq_nonneg _)
    (by simpa using occ_mem k) (by simpa using fourth_to_two (chord_mem M r a))
  simp only [rpow_two,←sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,←pow_mul,show 2*2=4 from rfl] at h
  simp only [Real.norm_eq_abs,sq_abs]
  refine h.trans_eq ?_
  rw [show (∫ w,chord M r a w^4 ∂noise)=_ from chord_fourth M r a,
    show ‖lineVector M r a 0‖^4=(‖lineVector M r a 0‖^2)^2 by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _),mixedBudget,basisFourth]
  ring

end UV.WilsonForm.FlightVacuum
