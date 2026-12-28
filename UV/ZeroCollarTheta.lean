import UV.ZeroCollarShift
import UV.ZeroCollarScale
import UV.ContinueNormalHolonomyProperTime

/-! Recover the relative Jacobi theta density from the model integral by absolute convergence at each fixed time. The rescaling acts on the entire interval. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ContinueNormalHolonomy

variable {a t s : ℝ}

def term (t a : ℝ) (j : ℤ) := model (((j:ℝ)-a)^2) t

theorem term_integrable (ht : 0<t) (a : ℝ) (j : ℤ) :
    Integrable (term t a j) radialMeasure :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (model_int (sq_nonneg _) ht.le)

theorem term_sum (ht : 0<t) (a : ℝ) :
    Summable (fun j => ∫ r,‖term t a j r‖ ∂radialMeasure) := by
  apply Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
    _ (gaussian_shift ht a)
  intro j
  have hi := (term_integrable ht a j).norm
  apply (integral_mono_ae hi (integrable_const _)
    (g:=fun _ => exp (-t*((j:ℝ)-a)^2)) ?_).trans_eq
  · simp [radialMeasure]
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioc
    (a:=(0:ℝ)) (b:=1))] with r hr
  have hp := hr.1
  rw [term,Real.norm_of_nonneg (model_range (sq_nonneg _) ht.le _).1]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
  exact (le_div_iff₀ (by positivity : 0<r^8)).mpr
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hp.le hr.2))

theorem term_theta (t a r : ℝ) : (∑' j,term t a j r)=normalTheta (t/r^8) a := by
  apply tsum_congr
  intro j
  unfold term model
  congr 1
  ring

theorem proxy_loss (ht : 0<t) (a : ℝ) :
    loss (fun x => proxy x t) a=
      free t*(∫ r in (0:ℝ)..1,relativeNormalTheta (t/r^8) a) := by
  let U := term t 0
  let W := term t a
  have hu := term_integrable ht 0
  have hw := term_integrable ht a
  have h (j) : Integrable (fun r => U j r-W j r) radialMeasure := (hu j).sub (hw j)
  have hi : Summable (fun j => ∫ r,‖U j r-W j r‖ ∂radialMeasure) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      ((term_sum ht 0).add (term_sum ht a))
    intro j
    rw [←integral_add (hu j).norm (hw j).norm]
    exact integral_mono (h j).norm ((hu j).norm.add (hw j).norm) fun _ => norm_sub_le _ _
  have he (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) :
      (∑' j,(U j r-W j r))=relativeNormalTheta (t/r^8) a := by
    have hp := hr.1
    have hs (b : ℝ) : Summable (fun j => term t b j r) := by
      refine (gaussian_shift (show 0<t/r^8 by positivity) b).congr ?_
      intro j
      unfold term model
      congr 1
      ring
    exact ((hs 0).tsum_sub (hs a)).trans (congrArg₂ (·-·) (term_theta _ _ _) (term_theta _ _ _))
  have hk (b : ℝ) : angular (fun x => proxy x t) b=free t*
      (∑' j,∫ r,term t b j r ∂radialMeasure) := by
    simp only [angular,sample,proxy,intervalIntegral.integral_of_le zero_le_one,tsum_mul_left]
    rfl
  have hs (b : ℝ) : Summable (fun j => ∫ r,term t b j r ∂radialMeasure) :=
    (hasSum_integral_of_summable_integral_norm (term_integrable ht b) (term_sum ht b)).summable
  rw [loss,hk,hk,←mul_sub,←(hs 0).tsum_sub (hs a),
    intervalIntegral.integral_of_le zero_le_one]
  congr 1
  simp_rw [←integral_sub (hu _) (hw _)]
  exact (integral_tsum_of_summable_integral_norm h hi).trans
    (setIntegral_congr_fun measurableSet_Ioc he)

end UV.QuarticTrace