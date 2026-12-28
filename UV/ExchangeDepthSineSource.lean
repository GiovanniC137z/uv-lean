import UV.ExchangeDepthSine
import UV.ExchangeDepthGreen

/-! A compact smooth source produces the full time plateau at the physical nonzero momentum. The temporal convolution is over the carrier line. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped RealInnerProductSpace
attribute [local instance] Real.fact_zero_lt_one
variable (M : Model)

def sourceTime := drive ‖momentum M‖ (plateau M)

theorem away {χ : ℝ→ℝ} {R : ℝ} (h : ∀ v,R < |v| → χ v=0) (v : ℝ) (hv : R < |v|) :
    deriv χ v=0 := by
  have e : χ =ᶠ[𝓝 v] (fun _=>0) :=
    (continuous_abs.continuousAt.eventually (Ioi_mem_nhds hv)).mono h
  rw [e.deriv_eq,deriv_const]

theorem pulse_zero (v : ℝ) (hv : M.T+1 < |v|) : (plateau M) v=0 :=
  (plateau M).zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact hv.le)

theorem source_zero (v : ℝ) (hv : M.T+1 < |v|) : sourceTime M v=0 := by
  simp [sourceTime,drive,pulse_zero M v hv,away (away (pulse_zero M)) v hv]

theorem compact_source : ContDiff ℝ ∞ (sourceTime M) ∧ HasCompactSupport (sourceTime M) := by
  refine ⟨drive_smooth _ (plateau M).contDiff,?_⟩
  apply HasCompactSupport.intro (isCompact_Icc (a:=-(M.T+1)) (b:=M.T+1))
  intro v hv
  exact source_zero M v (lt_of_not_ge fun h => hv (abs_le.mp h))

theorem source_shift (t : Icc (0:ℝ) M.T) :
    (∫ v,exp (-(‖momentum M‖*|(t:ℝ)-v|))*sourceTime M v/(2*‖momentum M‖))=1 := by
  let A := M.T+2
  have hA : M.T+1<A := by dsimp [A];linarith
  have p := M.ht
  have a : -A≤(t:ℝ) := by linarith [t.property.1]
  have b : (t:ℝ)≤A := by linarith [t.property.2]
  have l : M.T+1 < |-A| := by rw [abs_neg];exact hA.trans_le (le_abs_self A)
  have r : M.T+1 < |A| := hA.trans_le (le_abs_self _)
  have c := green_interval ‖momentum M‖ (plateau M).contDiff a b
    (pulse_zero M _ l) (pulse_zero M _ r) (away (pulse_zero M) _ l) (away (pulse_zero M) _ r)
  have one : (plateau M) t=1 := by
    apply (plateau M).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact t.property.2
  rw [intervalIntegral.integral_of_le (a.trans b),one,mul_one] at c
  have zero (v : ℝ) (h : v∉Ioc (-A) A) : integrand ‖momentum M‖ (plateau M) t v=0 := by
    have u : M.T+1 < |v| := by
      by_contra! bad
      obtain ⟨x,y⟩ := abs_le.mp bad
      exact h ⟨by linarith,by linarith⟩
    change _ * sourceTime M v=0
    rw [source_zero M _ u,mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero zero] at c
  rw [integral_div]
  exact (div_eq_iff (mul_pos (by norm_num : (0:ℝ)<2) (smooth_data M).2.1).ne').mpr
    (c.trans (one_mul _).symm)

end UV.BandExchange
