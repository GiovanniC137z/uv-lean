import UV.OpticalEndpointBundleLift

/-! A uniform spatial supremum for the periodized kernel. An individual surviving path also gives a globally bounded measurable slab entry. -/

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


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical
namespace Widened
variable {M} {p:M.Path} {a:ℝ} {F:SpinLift} (q:M.Widened p a F) (hi:M.inside p)
include q hi

theorem point (t:ℝ) (x y:Mesh) :
    ‖M.periodize F t x y‖≤a*(M.widenPrice*M.broad_images.choose)*
       (M.pulse (p.val (M.clip t)))⁻¹^(3+M.E.b) := by
  by_cases w:x.1∈M.cell ∧ y.1∈M.cell
  · have s:=M.broad_images.choose_spec.2 _ ⟨p.property _ (M.clip_in t),hi _ (M.clip_in t)⟩
      _ w.1 _ w.2
    refine (q.price t x y).trans ((mul_le_mul_of_nonneg_left s
      (mul_nonneg q.nn (M.spreadRate_nn _))).trans_eq ?_)
    rw [spreadRate,pow_add]
    ring
  · rw [periodize,if_neg w,norm_zero]
    exact mul_nonneg (mul_nonneg q.nn (mul_nonneg M.widen_nn M.broad_images.choose_spec.1))
      (pow_nonneg (inv_nonneg.mpr (M.pulse_pos (p.property _ (M.clip_in t))).le) _)

theorem pathwise : ∃ D:ℝ,0≤D ∧ ∀ t x y,‖M.periodize F t x y‖≤D := by
  obtain ⟨D,d⟩:=isCompact_Icc.bddAbove_image (M.E.rate_c p)
  have w:=mul_nonneg q.nn (mul_nonneg M.widen_nn M.broad_images.choose_spec.1)
  refine ⟨a*(M.widenPrice*M.broad_images.choose)*max 0 D,by positivity,
    fun t x y=>(q.point hi t x y).trans ?_⟩
  have h:=M.three_power (r:=p.val (M.clip t)) ⟨p.property _ (M.clip_in t),hi _ (M.clip_in t)⟩
  exact mul_le_mul_of_nonneg_left (h.trans
    ((d (mem_image_of_mem _ (M.clip_in _))).trans (le_max_right ..))) w

def entry (q:M.Widened p a F) (hi:M.inside p) : Entry Mesh where
  hop:=M.periodize F
  m:=q.period_m
  C:=(q.pathwise hi).choose
  nn:=(q.pathwise hi).choose_spec.1
  b:=(q.pathwise hi).choose_spec.2

end Widened

end Model

end UV.OpticalMoment
