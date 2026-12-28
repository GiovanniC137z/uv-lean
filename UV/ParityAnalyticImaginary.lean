import UV.ParityAnalyticSpectral
import UV.ParityAnalyticTransform

/-! The Poisson integral of the actual boundary density is the
imaginary part of the anchored Cauchy transform. The factor two
is from pairing the two Dirac parities before taking the phase. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure

theorem reverse_scale (f : ℝ → ℝ) (x : ℝ) {y : ℝ} (hy : 0<y) :
    (∫ t,(-y)*f (-(x+y*t)))= -(∫ v,f v) := by
  have he (t : ℝ) : -(x+y*t)= -x+(-y)*t := by ring
  simp_rw [he]
  rw [integral_const_mul,integral_comp_mul_left (fun v => f (-x+v)),
    integral_add_left_eq_self,abs_inv,abs_neg,abs_of_pos hy,smul_eq_mul]
  field_simp

theorem phase_kernel (b : ℝ → ℝ) {y : ℝ} (hy : 0<y) (x a t : ℝ) :
    (-y)*(resolvent b ((x:ℂ)+(y:ℂ)*I) a (-(x+y*t))).im=
      cauchy t*b (-(x+y*t)) := by
  simp only [resolvent,mul_im,ofReal_im,mul_re,ofReal_re,add_im,sub_im,I_im,I_re,
    add_re,Complex.inv_im,Complex.normSq_apply,zero_mul,zero_div,add_zero,sub_zero,
    zero_add,mul_one,neg_zero,cauchy]
  have he : 0<(x+ -(x+y*t))^2+y^2 := by positivity
  field_simp
  ring

variable {n : ℕ} (G : Covariance n)

theorem phase_full (z : ℂ) (a : ℝ) :
    (∫ v in Ioi (0:ℝ),(resolvent G.phase z a v).im)=∫ v,(resolvent G.phase z a v).im := by
  rw [←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ v : ℝ,v≠0 by simp [ae_iff]] with v hv
  rcases lt_or_gt_of_ne hv with h|h
  · rw [indicator_of_notMem (show v∉Ioi (0:ℝ) from not_lt.mpr h.le)]
    simp [resolvent,phase_negative G h]
  exact indicator_of_mem h _

theorem physical_im (ha : Holomorphic G) {a : ℝ} (ha' : 0<a) {z : ℂ} (hz : 0<z.im) :
    (transform G.phase a z).im=2*(paritySymbol G z).im := by
  obtain ⟨_,hc⟩ := guard_upper hz
  obtain ⟨_,hd⟩ := guard_real ha'
  have hi := resolvent_int G.measurable G.bound hc hd
  have h := reverse_scale (fun v => (resolvent G.phase z a v).im) z.re hz
  have hs : (z.re:ℂ)+(z.im:ℂ)*I=z := by simp
  have hk (t : ℝ) : -z.im*(resolvent G.phase z a (-(z.re+z.im*t))).im=
      cauchy t*G.phase (-(z.re+z.im*t)) := by
    simpa only [hs] using phase_kernel G.phase hz z.re a t
  simp_rw [hk] at h
  rw [phase_poisson G ha _ hz,hs] at h
  change Complex.imCLM (∫ v in Ioi (0:ℝ),resolvent G.phase z a v)=_
  rw [←Complex.imCLM.integral_comp_comm hi]
  simp only [Complex.imCLM_apply]
  rw [phase_full]
  linarith

end UV.ParityFinish
