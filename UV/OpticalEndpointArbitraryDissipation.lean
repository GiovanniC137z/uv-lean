import UV.OpticalEndpointArbitraryBoundary

/-! Accretivity with the exact terminal contribution. The advanced slot has the opposite sign because the vacuum fixes its final datum. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary



open SlabKernel

theorem time_mass (f:M.timeH) :
    M.m*‖M.Pleg f‖^2+‖⟪M.terminal,f⟫‖^2/2=⟪f,M.Pleg f⟫.re := by
  have h:=congrArg (fun g:M.timeH=>⟪f,g⟫) (M.boundary_identity f)
  have a:⟪f,M.Qleg (M.Pleg f)⟫=⟪M.Pleg f,M.Pleg f⟫ := by
    rw [←inner_conj_symm,←operator_transpose_pair M.slab M.forwardLeg,inner_conj_symm]
  have b:⟪f,M.Qleg f⟫=conj ⟪f,M.Pleg f⟫ := by
    rw [operator_transpose_pair M.slab M.forwardLeg,inner_conj_symm]
  simp only [inner_add_right,inner_smul_right,a,b,←inner_conj_symm f M.terminal,
    inner_self_eq_norm_sq_to_K,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  change (2*M.m:ℂ)*(‖M.Pleg f‖:ℂ)^2+((‖⟪M.terminal,f⟫‖^2:ℝ):ℂ)=_ at h
  have k:=congrArg Complex.re h
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,pow_two,
    mul_zero,zero_mul,add_zero,sub_zero] at k
  nlinarith

theorem time_mass_nonneg (f:M.timeH) : M.m*‖M.Pleg f‖^2≤⟪f,M.Pleg f⟫.re := by
  rw [←time_mass]
  exact le_add_of_nonneg_right (by positivity)

def timeStep (i:Bool) (f:ℝ→ℂ) (t:ℝ) := ∫ s,M.directSlot i t s*f s ∂M.slab

theorem timeStep_rep (f:ℝ→ℂ) (h:MemLp f 2 M.slab) :
    (∀ᵐ t ∂M.slab,M.Pleg (h.toLp f) t=M.timeStep false f t) ∧
    (∀ᵐ t ∂M.slab,(-M.Qleg (h.toLp f)) t=M.timeStep true f t) := by
  constructor
  · filter_upwards [operator_coe M.slab M.forwardLeg (h.toLp f)] with t ht
    rw [Pleg,ht,timeStep]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with s hs
    rw [hs];rfl
  · filter_upwards [operator_coe M.slab (transposeConj M.forwardLeg) (h.toLp f),
        Lp.coeFn_neg (M.Qleg (h.toLp f))] with t ht hv
    rw [hv,Pi.neg_apply,Qleg,ht,timeStep,←integral_neg]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with s hs
    rw [hs,←neg_mul]
    exact congrArg (· * f s) (M.reverse_slot false s t).symm

end Model

end UV.OpticalMoment
