import UV.MovingSeamMaxAttainment
import UV.MovingSeamMaxInverse

/-! Inverse powers of the radius have a square-integrable gradient for every positive real exponent. Use the same maximal estimate for the instantaneous inverse minimum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
variable {b ν d : ℝ} {N : ℕ}

def inverseSlope (d x : ℝ) := -d * x^(-d-1)

theorem inverse_derivative (d : ℝ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r : ℝ => r^(-d)) (inverseSlope d x) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')

theorem inverse_reg (d : ℝ) : ContDiffOn ℝ 1 (inverseSlope d) (Ioo (0:ℝ) 1) := by
  intro x hx
  exact (contDiffAt_const.mul (Real.contDiffAt_rpow_const (p:=-d-1) (n:=1)
    (Or.inl hx.1.ne'))).contDiffWithinAt

theorem inverse_slope_integrable (hd : 0 < d) :
    Integrable (fun x => |inverseSlope d x|^(2:ℝ)) f.marginalLaw := by
  have h := (inverse_finite f (show 0 < (d+1)*2 by positivity)).const_mul ((-d)^2)
  refine h.congr ?_
  filter_upwards [charged_interior f] with x hx
  rw [inverseSlope,Real.rpow_two,sq_abs,mul_pow,abs_of_pos hx.1,
    show -((d+1)*2) = (-d-1)*(2:ℝ) by ring,Real.rpow_mul hx.1.le,Real.rpow_two]

theorem inverse_start (hd : 0 < d) :
    MemLp (fun p : M.Path => p.val 0 ^ (-d)) 2 (f.charged M.ht) := by
  have h : Measurable (fun r : ℝ => r ^ (-d)) := measurable_id.pow_const _
  have hm : (f.charged M.ht).map (fun p => p.val 0) = f.marginalLaw := M.at_zero f
  apply (memLp_two_iff_integrable_sq_norm (h.comp (observe 0)).aestronglyMeasurable).mpr
  have hz : Integrable (fun x : ℝ => ‖x^(-d)‖^2) f.marginalLaw := by
    refine (inverse_finite f (show 0 < d*2 by positivity)).congr ?_
    filter_upwards [charged_interior f] with x hx
    rw [Real.norm_eq_abs,sq_abs,abs_of_pos hx.1,←neg_mul,Real.rpow_mul hx.1.le,Real.rpow_two]
  rw [←hm] at hz
  exact hz.comp_measurable (observe 0)

def unitPhase (T : ℝ) : CWeight T where
  h _ := 1
  d _ := 0
  diff _ := hasDerivAt_const _ _
  smooth := continuous_const
  bound _ _ := (norm_one).le

theorem inverse_oscillation (hd : 0 < d) :
    MemLp ((unitPhase M.T).oscillation M (fun x => x^(-d))) 2 (f.charged M.ht) := by
  have h := ((unitPhase M.T).maximal_inequality f M le_rfl (inverse_derivative d)
    (inverse_reg d) (inverse_slope_integrable f hd)).1
  norm_num at h
  exact h

end UV.MovingChargedDepth.Maximal
