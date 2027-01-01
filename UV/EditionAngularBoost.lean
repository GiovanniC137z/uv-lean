import UV.NextElasticMark
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Absolute convergence of the longitudinal Gauss coefficient after the
pointwise transverse cancellation. The spatial dilation cancels the
shell-radius density u³ in precisely three spatial dimensions. -/
noncomputable section
namespace UV.AngularWilson
open MeasureTheory Set Real DiracTransfer Elastic

local notation "K" => EuclideanSpace ℝ (Fin 3)

theorem ball_cont : Continuous ballMark := by
  have h : Continuous fun y : ℝ => EuclideanSpace.single (0:Fin 248) y := by
    have e : (fun y : ℝ => EuclideanSpace.single (0:Fin 248) y) =
        fun y : ℝ => y • EuclideanSpace.single (0:Fin 248) (1:ℝ) := by
      ext y i
      simp [EuclideanSpace.single_apply]
    rw [e]; fun_prop
  exact Complex.continuous_re.comp (normal_shell_characteristic_continuous.comp h)

theorem spatial_ball : Integrable (fun k : K => ballMark ‖k‖ ^ 2) := by
  obtain ⟨C,hC,h⟩ := normal_shell_characteristic_decay (Fin 248) (by simp)
  have hc := integrable_one_add_norm (E:=K) (μ:=volume) (r:=4) (by norm_num)
  apply (hc.const_mul (C^2)).mono' ((ball_cont.comp continuous_norm).pow 2).aestronglyMeasurable
  filter_upwards with k
  have b : |ballMark ‖k‖| ≤ C/(1+‖k‖)^2 :=
    (Complex.abs_re_le_norm _).trans (by simpa [EuclideanSpace.norm_single] using h (EuclideanSpace.single (0:Fin 248) ‖k‖))
  rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) b 2).trans_eq ?_
  rw [Real.rpow_neg (by positivity)]
  norm_num
  rw [div_pow,←pow_mul]; norm_num [div_eq_mul_inv]

def gauss (L : ℝ) (k : K) := 4 * ∫ u in Ioc (0:ℝ) 1, u^3*ballMark (L*‖k‖*u)^2

theorem gauss_integrable {L : ℝ} (hl : 0<L) : Integrable (gauss L) := by
  let f := fun k : K => ballMark ‖L • k‖^2
  have hi : Integrable f := (integrable_comp_smul_iff volume _ hl.ne').mpr spatial_ball
  have hc : Continuous f := (ball_cont.comp (by fun_prop : Continuous (fun k : K => ‖L • k‖))).pow 2
  let A := fun p : ℝ × K => p.1^3*f (p.1 • p.2)
  have hj : Integrable A ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) := by
    apply (integrable_prod_iff (by unfold A; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact ((integrable_comp_smul_iff volume f hu.1.ne').mpr hi).const_mul (u^3)
    · apply (integrable_const (∫ k,‖f k‖)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h : 0<u := hu.1
      simp only [A,norm_mul,Real.norm_of_nonneg (pow_pos h 3).le,integral_const_mul]
      have e : (∫ k,‖f (u • k)‖) = (u^3)⁻¹ * ∫ k,‖f k‖ := by
        simpa using Measure.integral_comp_smul_of_nonneg volume (fun k => ‖f k‖) u (hR:=h.le)
      rw [e,mul_inv_cancel_left₀ (by positivity)]
  apply (hj.integral_prod_right.const_mul 4).congr
  filter_upwards with k
  unfold gauss
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  simp only [A,f,norm_smul,Real.norm_of_nonneg hl.le,Real.norm_of_nonneg hu.1.le]
  ring_nf

theorem pair_mark_integrable {m L : ℝ} (hm : 0<m) (hl : 0<L) :
    IntegrableOn (fun s => lightMark L m (-s)^2) (Ioi (4*m^2)) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (weight L m) 0
    (show 0<(2*m^2)⁻¹ by positivity)).mpr (by simpa using weight_integrable hl hm)
  have h' := ((measurePreserving_sub_right volume (4*m^2)).integrableOn_comp_preimage
    (MeasurableEquiv.subRight (4*m^2)).measurableEmbedding).mpr h
  apply (h'.mono_set (show Ioi (4*m^2) ⊆ (fun x => x - 4*m^2) ⁻¹' Ioi 0 from
    fun s hx => show (0:ℝ) < s - 4*m^2 from sub_pos.mpr (show 4*m^2<s from hx))).congr
  filter_upwards with s
  dsimp [weight,lightMark]
  congr 4
  field_simp
  ring

def rho (L m s : ℝ) :=
  (1+2*m^2/s)*√(1-4*m^2/s)*lightMark L m (-s)^2/(12*π^2)

theorem gauss_pair {m L : ℝ} (hm : 0<m) (hl : 0<L) (e : ℝ) :
    Integrable (fun k : K => e^2/4/(2*π)^3 *
      (gauss L k * ∫ s in Ioi (4*m^2), rho L m s / √(‖k‖^2+s))) := by
  let A := fun p : K × ℝ => gauss L p.1 * (rho L m p.2 / √(‖p.1‖^2+p.2))
  have hg : Measurable (gauss L) := by
    have h : Continuous (fun p : K × ℝ => p.2^3*ballMark (L*‖p.1‖*p.2)^2) := by
      have := ball_cont
      fun_prop
    exact measurable_const.mul h.stronglyMeasurable.integral_prod_right'.measurable
  have ha : Measurable A := by
    have := ball_cont
    unfold A rho lightMark
    fun_prop
  have hj : Integrable A (volume.prod (volume.restrict (Ioi (4*m^2)))) := by
    have hi := (gauss_integrable hl).norm.mul_prod (pair_mark_integrable hm hl)
    apply (hi.mul_const (2/(12*π^2)/m)).mono' ha.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure K))).ae (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioi (a:=4*m^2)))] with p hp
    have hs : 4*m^2<p.2 := hp
    have h0 : 0<p.2 := lt_trans (by positivity) hs
    have hx : (1+2*m^2/p.2)*√(1-4*m^2/p.2) ≤ 2 := by
      have hu : 2*m^2/p.2 ≤ 1 := (div_le_one h0).mpr (by nlinarith)
      apply (mul_le_of_le_one_right (by positivity) (sqrt_le_one.mpr (by simp; positivity))).trans
      linarith
    have hm' : m ≤ √(‖p.1‖^2+p.2) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p.1‖])
    dsimp only [A,rho]
    rw [norm_mul,Real.norm_of_nonneg (r:=((1+2*m^2/p.2)*√(1-4*m^2/p.2)*lightMark L m (-p.2)^2/(12*π^2)/√(‖p.1‖^2+p.2))) (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div₀
      (show 0≤2 * lightMark L m (-p.2)^2 / (12*π^2) by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (sq_nonneg _)) (by positivity))
      hm hm') (norm_nonneg _)) ?_
    exact le_of_eq (by ring)
  simpa only [A, integral_const_mul] using
    hj.integral_prod_left.const_mul (e^2/4/(2*π)^3)

end UV.AngularWilson
