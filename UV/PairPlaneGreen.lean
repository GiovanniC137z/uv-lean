import UV.PairPlaneMass
import UV.BesselMoments

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

theorem sep_pos_ae (d : ℕ) (hL : 0 < L) : ∀ᵐ p ∂pair d, 0 < sep L p := by
  let S := {p : Y d × Y d | sep L p = 0}
  let f := S.indicator (fun _ => (1:ℝ))
  have hm : MeasurableSet S := (isClosed_eq (diff_cont d L).norm continuous_const).measurableSet
  have hi : Integrable f (pair d) := (integrable_const _).indicator hm
  have hp : 0 ≤ f := indicator_nonneg (by simp)
  have he : (∫ p, f p ∂pair d) = 0 := by
    apply le_antisymm _ (integral_nonneg hp)
    have h := (W_limit d hL).mul (nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0))
    rw [mul_zero] at h
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    change _ ≤ W d L t/t*t
    rw [div_mul_cancel₀ _ ht'.ne']
    apply integral_mono hi (heat_int d L ht')
    intro p
    by_cases hz : p ∈ S
    · unfold f
      rw [indicator_of_mem hz]
      simp [heat,show sep L p = 0 from hz]
    unfold f
    rw [indicator_of_notMem hz]
    exact (exp_pos _).le
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp hi).mp he] with p hp'
  apply lt_of_le_of_ne (norm_nonneg _)
  intro h
  have hm' : p ∈ S := h.symm
  simp [f,hm'] at hp'

theorem K0_rescale {a : ℝ} (ha : 0 < a) (hx : 0 < x) :
    modifiedBesselK 0 (a*√x) = (1/2:ℝ) * ∫ t in Ioi (0:ℝ),
      exp (-x*t)/t * exp (-a^2/(4*t)) := by
  let c := 2*√x/a
  have hc : 0 < c := by unfold c; positivity
  let f (s : ℝ) := s^((0:ℝ)-1)*exp (-(a*√x/2)*(s+s⁻¹))
  have h := integral_comp_mul_left_Ioi f 0 hc
  rw [mul_zero,smul_eq_mul] at h
  unfold modifiedBesselK
  congr 1
  change (∫ s in Ioi (0:ℝ), f s) = _
  rw [←mul_inv_cancel_left₀ hc.ne' (∫ s in Ioi (0:ℝ), f s),← h,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hex : -(a*√x/2)*(c*t+(c*t)⁻¹) = -x*t + -a^2/(4*t) := by
    unfold c
    field_simp
    nlinarith [sq_sqrt hx.le]
  dsimp only [f]
  rw [hex,exp_add,show (0:ℝ)-1= -1 by norm_num,Real.rpow_neg (by positivity),Real.rpow_one]
  field_simp

abbrev dt := volume.restrict (Ioi (0:ℝ))
def Phi (d : ℕ) (L x : ℝ) := (1/2:ℝ) * ∫ v in Ioi (0:ℝ), b d L v/(x+v)
def spectral (d : ℕ) (L x t v : ℝ) := exp (-x*t)*(exp (-t*v)*b d L v)

theorem spectral_int (d : ℕ) (hL : 0 < L) (hx : 0 < x) :
    Integrable (Function.uncurry (spectral d L x)) (dt.prod dt) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).integrable.mul_prod (b_int d hL).integrable
  apply hi.mono' (by unfold Function.uncurry spectral; fun_prop)
  have hp : ∀ᵐ t ∂dt, 0 < t := ae_restrict_mem measurableSet_Ioi
  filter_upwards [quasiMeasurePreserving_fst.ae hp,quasiMeasurePreserving_snd.ae hp] with z ht hv
  change ‖exp (-x*z.1)*(exp (-z.1*z.2)*b d L z.2)‖ ≤ _
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (b_range d L _).1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (b_range d L _).1
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hv.le)))
    (exp_pos _).le


def green (L x t : ℝ) (p : Y d × Y d) := exp (-x*t)/t * heat L t p
def proper (d : ℕ) (L x t : ℝ) := exp (-x*t)/t * W d L t

theorem spectral_section (d : ℕ) (L x : ℝ) (ht : 0 < t) :
    (∫ v, spectral d L x t v ∂dt) = proper d L x t := by
  unfold spectral proper dt
  rw [integral_const_mul,W_laplace d L ht]
  field_simp

theorem proper_int (d : ℕ) (hL : 0 < L) (hx : 0 < x) : Integrable (proper d L x) dt := by
  apply (spectral_int d hL hx).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact spectral_section d L x ht

theorem proper_eq (d : ℕ) (hL : 0 < L) (hx : 0 < x) :
    (1/2:ℝ) * (∫ t, proper d L x t ∂dt) = Phi d L x := by
  have he : (∫ t, proper d L x t ∂dt) = ∫ t, ∫ v, spectral d L x t v ∂dt ∂dt := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (spectral_section d L x ht).symm
  rw [he,integral_integral_swap (spectral_int d hL hx),Phi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have h : 0 < x+v := add_pos hx hv
  have hh (t) : spectral d L x t v = exp (-(x+v)*t)*b d L v := by
    rw [spectral,←mul_assoc,←exp_add]
    ring_nf
  simp_rw [hh]
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr h)]
  rw [mul_zero,exp_zero,neg_div_neg_eq]
  ring

theorem green_int (d : ℕ) (hL : 0 < L) (hx : 0 < x) :
    Integrable (Function.uncurry (green L x)) (dt.prod (pair d)) := by
  apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry green heat sep; fun_prop)).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (heat_int d L ht).const_mul (exp (-x*t)/t)
  apply (proper_int d hL hx).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  unfold proper W
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  exact (Real.norm_of_nonneg (show 0 ≤ exp (-x*t)/t*heat L t p by unfold heat; positivity)).symm

theorem K0_int (d : ℕ) (hL : 0 < L) (hx : 0 < x) :
    Integrable (fun p => modifiedBesselK 0 (sep L p*√x)) (pair d) := by
  apply ((green_int d hL hx).integral_prod_right.const_mul (1/2:ℝ)).congr
  filter_upwards [sep_pos_ae d hL] with p hp
  exact (K0_rescale hp hx).symm

theorem K0_pair (d : ℕ) (hL : 0 < L) (hx : 0 < x) :
    (∫ p, modifiedBesselK 0 (sep L p*√x) ∂pair d) =
      (1/2:ℝ) * (∫ t, proper d L x t ∂dt) := by
  have he : (∫ t, proper d L x t ∂dt) = ∫ t, ∫ p, green L x t p ∂pair d ∂dt := by
    simp_rw [green,integral_const_mul,proper,W]
  rw [he,integral_integral_swap (green_int d hL hx),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [sep_pos_ae d hL] with p hp
  exact K0_rescale hp hx

theorem K0_Stieltjes (d : ℕ) (hL : 0 < L) (hx : 0 < x) :
    (∫ p, modifiedBesselK 0 (sep L p*√x) ∂pair d) =
      (1/2:ℝ) * ∫ v in Ioi (0:ℝ), b d L v/(x+v) :=
  (K0_pair d hL hx).trans (proper_eq d hL hx)

end UV.PairPlane
