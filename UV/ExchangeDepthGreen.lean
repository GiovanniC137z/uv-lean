import UV.SwitchedFinishJet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Invert the carrier-time oscillator covariance on a smooth compact pulse. This is the actual Maxwell source shift on a fixed nonzero spatial mode. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def drive (d : ℝ) (χ : ℝ→ℝ) (v : ℝ) := d^2*χ v-deriv (deriv χ) v
def integrand (d : ℝ) (χ : ℝ→ℝ) (t v : ℝ) := exp (-(d*|t-v|))*drive d χ v

theorem smooth_next {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (deriv χ) :=
  ContDiff.deriv' (n:=∞) h

theorem drive_smooth (d : ℝ) {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (drive d χ) := (contDiff_const.mul h).sub (smooth_next (smooth_next h))

theorem ij (d t : ℝ) {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ) :
    Continuous (integrand d χ t) := by
  have a := (drive_smooth d h).continuous
  unfold integrand
  fun_prop

def primitive (k t : ℝ) (χ : ℝ→ℝ) (s : ℝ) :=
  exp (k*(s-t))*(k*χ s - deriv χ s)

theorem fundamental (k t : ℝ) {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ) (s : ℝ) :
    HasDerivAt (primitive k t χ) (exp (k*(s-t))*drive k χ s) s := by
  have a := (h.differentiable (by simp) s).hasDerivAt
  have b := ((smooth_next h).differentiable (by simp) s).hasDerivAt
  convert ((((hasDerivAt_id' s).sub_const t).const_mul k).exp.mul ((a.const_mul k).sub b)) using 1
  simp only [drive,Pi.sub_apply]
  ring

theorem green_interval {a b t : ℝ} (d : ℝ) {χ : ℝ→ℝ} (h : ContDiff ℝ ∞ χ)
    (ha : a≤t) (hb : t≤b) (ua : χ a=0) (ub : χ b=0) (va : deriv χ a=0) (vb : deriv χ b=0) :
    (∫ v in a..b,integrand d χ t v)=2*d*χ t := by
  have c := ij d t h
  have l : (∫ v in a..t,integrand d χ t v) = primitive d t χ t-primitive d t χ a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive d t χ) ?_ (c.intervalIntegrable a t)
    intro v hv
    rw [uIcc_of_le ha] at hv
    rw [integrand,abs_of_nonneg (sub_nonneg.mpr hv.2),show -(d*(t-v))=d*(v-t) by ring]
    exact fundamental d t h v
  have r : (∫ v in t..b,integrand d χ t v) = primitive (-d) t χ b-primitive (-d) t χ t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive (-d) t χ) ?_ (c.intervalIntegrable t b)
    intro v hv
    rw [uIcc_of_le hb] at hv
    have g := fundamental (-d) t h v
    rw [integrand,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv.1),←neg_mul]
    simpa only [drive,neg_sq] using g
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable a t)
    (c.intervalIntegrable t b),l,r]
  simp [primitive,ua,ub,va,vb]
  ring

end UV.BandExchange
