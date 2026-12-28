import UV.ParityAnalyticPrimitive

/-! Integration by parts for the Cauchy kernel against a primitive
of at most linear growth. The boundary terms at both infinities
are estimated directly. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def rate (t : ℝ) := -(2*t)/(1+t^2)^2

theorem rate_deriv (t : ℝ) : HasDerivAt cauchy (rate t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_add 1).inv (by positivity)
  simpa [cauchy,rate] using h

theorem rate_cont : Continuous rate := by
  unfold rate
  fun_prop (disch:=first | positivity | intro t;positivity)

variable {C : ℝ} {B : ℝ → ℝ}

theorem rate_bound {t : ℝ} (hc : 0≤C) (hb : |B t|≤C*|t|) :
    ‖rate t * B t‖ ≤ cauchy t*(2*C) := by
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
  rw [rate,abs_div,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (show 0<(1+t^2)^2 by positivity),cauchy]
  have he : (2*|t|)*(C*|t|)=2*C*t^2 := by
    rw [show 2*|t|*(C*|t|)=2*C*|t|^2 by ring,sq_abs]
  rw [div_mul_eq_mul_div,he]
  field_simp
  nlinarith

theorem rate_int (hc : 0≤C) (h : Continuous B) (hb : ∀ t,|B t|≤C*|t|) :
    Integrable (fun t => rate t * B t) :=
  (cauchy_int.mul_const (2*C)).mono' (rate_cont.mul h).aestronglyMeasurable
    (.of_forall fun t => rate_bound hc (hb t))

theorem kernel_end {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop)
    (hc : 0≤C) (hb : ∀ t,|B t|≤C*|t|) :
    Tendsto (cauchy * B) l (𝓝 0) := by
  have he : Tendsto (fun t => C/|t|) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with t ht
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (cauchy_pos t)]
  refine (mul_le_mul_of_nonneg_left (hb t) (cauchy_pos t).le).trans ?_
  have hh : 0<|t| := ht
  rw [cauchy]
  field_simp
  nlinarith [sq_abs t,show C*|t|^2=C*t^2 by rw [sq_abs]]

theorem primitive_kernel {g : ℝ → ℝ} (hc : 0≤C) (hg : Continuous g)
    (hg' : ∀ t,|g t|≤C) (hb : ∀ t,|B t|≤C*|t|) (hd : ∀ t,HasDerivAt B (g t) t) :
    (∫ t,cauchy t*g t)= -(∫ t,rate t*B t) := by
  have h : Continuous B := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi : Integrable (cauchy*g) :=
    (cauchy_int.mul_const C).mono' (cauchy_cont.mul hg).aestronglyMeasurable
      (.of_forall fun t => cauchy_mul (hg' t) t)
  have ha : Tendsto (fun t : ℝ => |t|) atTop atTop :=
    tendsto_id.congr' ((eventually_ge_atTop 0).mono fun _ ht => (abs_of_nonneg ht).symm)
  have hz : Tendsto (fun t : ℝ => |t|) atBot atTop :=
    tendsto_neg_atBot_atTop.congr' ((eventually_le_atBot 0).mono fun _ ht => (abs_of_nonpos ht).symm)
  have he := integral_mul_deriv_eq_deriv_mul rate_deriv hd hi (rate_int hc h hb)
    (kernel_end hz hc hb) (kernel_end ha hc hb)
  simpa only [sub_zero,zero_sub] using he

end UV.ParityFinish
