import UV.ZeroKuboVacOscillator
import UV.ZeroKuboVacYoung

/-! The total variation of the moving oscillator response is at most twice the time lag. This removes the inverse frequency in the carrier translation estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open Real
open scoped RealInnerProductSpace
variable {k : ℝ} (hk : 0<k) (t u : ℝ)

include hk
theorem pulse_lag_le (h : t≤u) :
    (∫ s,|pulse k t s-pulse k u s|) ≤ 2*(u-t) := by
  let c := exp (k*(t-u))
  have hc : c≤1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr h))
  have he (s) : |pulse k t s-pulse k u s|=pulse k t s+pulse k u s-2*c*pulse k t s := by
    by_cases hs : s≤t
    · have hh : pulse k u s=c*pulse k t s := by
        simp only [pulse,if_pos hs,if_pos (hs.trans h),c,←exp_add]
        ring_nf
      rw [hh,abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left (pulse_nn ..) hc))]
      ring
    rw [show pulse k t s=0 by simp [pulse,hs]]
    simp [abs_of_nonneg (pulse_nn k u s)]
  simp_rw [he]
  rw [integral_sub ((pulse_int hk t).add (pulse_int hk u)) ((pulse_int hk t).const_mul _),
    integral_add (pulse_int hk t) (pulse_int hk u),integral_const_mul,
    pulse_area hk,pulse_area hk]
  have hc' : k*(t-u)+1≤c := Real.add_one_le_exp _
  field_simp
  linarith

theorem pulse_lag :
    (∫ s,|pulse k t s-pulse k u s|) ≤ 2*|t-u| := by
  rcases le_total t u with h|h
  · rw [abs_sub_comm t u,abs_of_nonneg (sub_nonneg.mpr h)]
    exact pulse_lag_le hk _ _ h
  simp_rw [abs_sub_comm (pulse k t _) (pulse k u _)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact pulse_lag_le hk _ _ h

def response (hk : 0<k) (x : Signal) (t : ℝ) := ⟪x,source hk t⟫
theorem response_cont (x : Signal) : Continuous (response hk x) :=
  continuous_const.inner (source_cont hk)

theorem response_pair (x : Signal) :
    Integrable (fun s => pulse k t s*x s) ∧ response hk x t = ∫ s,pulse k t s*x s := by
  have he : (fun s => ⟪x s,source hk t s⟫) =ᵐ[volume] fun s => pulse k t s*x s := by
    filter_upwards [source_ae hk t] with s hs
    rw [hs,RCLike.inner_apply,conj_trivial]
  exact ⟨(L2.integrable_inner (𝕜:=ℝ) x (source hk t)).congr he,
    (L2.inner_def x (source hk t)).trans (integral_congr_ae he)⟩

theorem response_rotate (x : Signal) :
    Integrable (fun s => pulse k t s*x (u+s)) ∧
      response hk x (u+t)=∫ s,pulse k t s*x (u+s) := by
  have he : (fun s => pulse k t s*x (u+s))=
      (fun s => pulse k (u+t) (u+s)*x (u+s)) := by
    ext s
    simp only [pulse,add_le_add_iff_left,add_sub_add_left_eq_sub]
  rw [he]
  exact ⟨(response_pair hk (u+t) x).1.comp_measurePreserving
    (measurePreserving_add_left _ u),
    (response_pair hk (u+t) x).2.trans
      (integral_add_left_eq_self (fun s => pulse k (u+t) s*x s) u).symm⟩

end UV.SlabPhoton.Vacuum
