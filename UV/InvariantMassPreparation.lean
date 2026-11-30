import UV.ContinuationSectorPlane
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Normal displacement and its normalized relative-momentum wave function
for the spinless invariant-mass comparison. -/

noncomputable section
open MeasureTheory Set Real UV.SectorPlane
namespace UV.InvariantMass

def density (b r : ℝ) := 5*r^4*exp (-b*r^((2:ℝ)/3))
def profile (L : ℝ) (k : Spatial) := ∫ r in Ioc (0:ℝ) 1, density ((L*‖k‖)^2) r

private theorem density_continuous (b : ℝ) : Continuous (density b) := by unfold density; fun_prop (disch := norm_num)

private theorem density_int (b : ℝ) : IntegrableOn (density b) (Ioc (0:ℝ) 1) :=
  (density_continuous b).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem profile_measurable (L : ℝ) : Measurable (profile L) := by
  have h : Measurable (fun z : Spatial × ℝ => density ((L*‖z.1‖)^2) z.2) := by unfold density; fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable

theorem profile_pos (L : ℝ) (k : Spatial) : 0<profile L k := by
  unfold profile
  apply (integral_pos_iff_support_of_nonneg_ae _ (density_int _)).2
  · apply (measure_mono (show Ioc (0:ℝ) 1 ⊆ Function.support (density ((L*‖k‖)^2)) from
      fun r hr => (by dsimp [density]; exact mul_pos (mul_pos (by norm_num) (pow_pos hr.1 _)) (exp_pos _) : 0<density _ r).ne')).trans_lt' _
    simp [Measure.restrict_apply,Real.volume_Ioc]
  · exact ae_of_all _ fun r => by dsimp [density]; positivity

private theorem density_mass : (∫ r in Ioc (0:ℝ) 1, 5*r^4)=1 := by
  rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,integral_pow]
  norm_num

theorem profile_le_one (L : ℝ) (k : Spatial) : profile L k≤1 := by
  rw [←density_mass]
  apply setIntegral_mono_on (density_int _) ((continuous_const.mul (continuous_id.pow 4)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
  intro r hr
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (rpow_nonneg hr.1.le _)))

theorem profile_tail {L : ℝ} (hL : 0<L) {k : Spatial} (hk : k≠0) :
    profile L k ≤ (15/2*Gamma (15/2))/(L*‖k‖)^15 := by
  let x := L*‖k‖
  have hx : 0<x := mul_pos hL (norm_pos_iff.mpr hk)
  have hf := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : 0<(2:ℝ)/3)
    (by norm_num : -1<(4:ℝ)) (sq_pos_of_pos hx)
  have he : (∫ r in Ioi (0:ℝ), density (x^2) r) = (15/2*Gamma (15/2))/x^15 := by
    unfold density
    simp_rw [mul_assoc (5:ℝ),integral_const_mul]
    norm_num only [show ((4:ℝ)+1)/(2/3) = 15/2 by norm_num,show -((4:ℝ)+1)/(2/3)= -(15/2) by norm_num,
      show (1:ℝ)/(2/3)=3/2 by norm_num,Real.rpow_ofNat] at hf
    rw [hf]
    have hpow : (x^2)^(-(15/2):ℝ)=(x^15)⁻¹ := by
      rw [←rpow_natCast_mul hx.le,show (↑(2:ℕ):ℝ)* -(15/2) = -(15:ℝ) by norm_num,rpow_neg hx.le,Real.rpow_ofNat]
    rw [hpow]; ring
  have hg : 0<Gamma (15/2) := Gamma_pos_of_pos (by norm_num)
  have hi : IntegrableOn (density (x^2)) (Ioi (0:ℝ)) := by
    apply Integrable.of_integral_ne_zero
    rw [he]; positivity
  apply (setIntegral_mono_set hi (ae_of_all _ fun r => by dsimp [density]; positivity)
    (Filter.Eventually.of_forall (fun _ hr => hr.1) : Ioc (0:ℝ) 1 ≤ᵐ[volume] Ioi 0)).trans_eq he

theorem profile_decay {L : ℝ} (hL : 0<L) : ∃ C : ℝ, 0<C ∧
    ∀ k, profile L k ≤ C/(1+‖k‖)^15 := by
  let B := 15/2*Gamma (15/2)/L^15
  have hb : 0<B := by dsimp [B]; exact div_pos (mul_pos (by norm_num) (Gamma_pos_of_pos (by norm_num))) (pow_pos hL _)
  refine ⟨2^15*(1+B),by positivity,fun k => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  by_cases hk : ‖k‖≤1
  · have h := mul_le_mul (profile_le_one L k) (pow_le_pow_left₀ (by positivity) (show 1+‖k‖≤2 by linarith) 15)
      (by positivity) zero_le_one
    linarith only [h, hb]
  · have hp : 0<‖k‖ := by linarith
    have ht := profile_tail hL (norm_pos_iff.mp hp)
    rw [mul_pow,le_div_iff₀ (by positivity)] at ht
    have hbnd : profile L k*‖k‖^15 ≤ B := (le_div_iff₀ (pow_pos hL 15)).mpr (by nlinarith only [ht])
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show 1+‖k‖≤2*‖k‖ by linarith) 15) (profile_pos L k).le
    rw [mul_pow] at hs
    linarith only [hs,hbnd]

theorem profile_square_integrable {L : ℝ} (hL : 0<L) : Integrable (fun k => profile L k^2) := by
  obtain ⟨C,hC,H⟩ := profile_decay hL
  have hi : Integrable (fun k : Spatial => (1+‖k‖)^(-(15:ℝ))) :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  apply (hi.const_mul C).mono' ((profile_measurable L).pow_const 2).aestronglyMeasurable
  refine ae_of_all _ fun k => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _),rpow_neg (by positivity),Real.rpow_ofNat,←div_eq_mul_inv]
  exact (by nlinarith [mul_nonneg (profile_pos L k).le (sub_nonneg.mpr (profile_le_one L k))] : profile L k^2≤profile L k).trans (H k)

end UV.InvariantMass
