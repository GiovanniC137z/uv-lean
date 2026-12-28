import UV.OpticalEndpointInfiniteToll

/-! Integrate the full shifted spatial carrier over the selected Euclidean three-space. The Jacobian is inverse lapse to the power three halves. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open ContinuousLoop

def spatialProfile (x : Spatial) := exp (-(M.κ/2)*‖x‖^2)

theorem spatialProfile_int : Integrable M.spatialProfile := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=Spatial)
    (b:=((M.κ/2:ℝ):ℂ)) (by simpa using half_pos M.hk) 0 0).norm
  change Integrable (fun x : Spatial=>exp (-(M.κ/2)*‖x‖^2))
  simpa [Complex.norm_exp,Complex.mul_re,←Complex.ofReal_pow] using h

theorem heat_shifted {r : ℝ} (hr : 0<r) (s : Spatial) :
    Integrable (fun k=>M.heat r (k+s)) ∧
    (∫ k,M.heat r (k+s))=(M.pulse r)⁻¹^3 * ∫ k,M.spatialProfile k := by
  have p:=M.pulse_pos hr
  have e : M.heat r = fun k=>M.spatialProfile (M.pulse r • k) := by
    ext k
    rw [heat,spatialProfile,norm_smul,Real.norm_of_nonneg p.le]
    congr 1;ring
  rw [e]
  refine ⟨((integrable_comp_smul_iff volume _ p.ne').mpr M.spatialProfile_int).comp_add_right _,?_⟩
  rw [integral_add_right_eq_self (fun k=>M.spatialProfile (M.pulse r • k)) s,
    Measure.integral_comp_smul_of_nonneg volume _ _ (hR:=p.le),finrank_euclideanSpace_fin,
    smul_eq_mul,inv_pow]

theorem spatial_trace (n : ℕ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) (s : Spatial) :
    Integrable (fun k=>M.sliceLoss n r*M.envelope r (k+s)) ∧
    (∫ k,M.sliceLoss n r*M.envelope r (k+s))≤(∫ k,M.spatialProfile k)*M.widened.E.rate r := by
  obtain ⟨m,e⟩:=M.heat_shifted hr.1 s
  refine ⟨(m.const_mul _).const_mul _,?_⟩
  unfold envelope
  rw [integral_const_mul,integral_const_mul,e]
  refine le_trans (b:=(∫ k,M.spatialProfile k)*(M.localLoss n r*(M.pulse r)⁻¹^3)) ?_
    (mul_le_mul_of_nonneg_left (M.continuous_trace_rate n hr)
      (integral_nonneg fun _=>exp_nonneg _))
  unfold localLoss
  exact le_of_eq (by ring)

end Model

end UV.OpticalMoment
