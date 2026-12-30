import UV.AxialWitness

/-! The first variation survives passage to the heat trace. The inverse-spectral Taylor error is little-o of the absolute shift. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

variable {α β : Type} {a : ℝ}


theorem contact_deriv (x : RealRadialL2) :
    Tendsto (fun a => ∫ r,(gap 0 a r 0/ |a|)*neutralResponse x r ∂μ) (𝓝[≠] 0)
      (𝓝 (witness x)) := by
  change Tendsto _ _ (𝓝 (∫ r,tested x r ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖tested x r‖)
    (.of_forall fun _ => ?_) ?_ (tested_int x).norm ?_
  · apply Measurable.aestronglyMeasurable
    exact Measurable.mul (by unfold gap wave collarDepth;fun_prop) (neutralResponse_continuous x).measurable
  · filter_upwards [small] with a ha
    filter_upwards [circle_ae] with r hr
    rw [tested,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs (contact r),
      abs_of_nonneg (contact_bound (Ioo_subset_Ioc_self hr)).1]
    exact mul_le_mul_of_nonneg_right (surface_bound ha.1 (Ioo_subset_Ioc_self hr)) (norm_nonneg _)
  exact .of_forall fun r => (surface_limit r).mul_const _

theorem surface_deriv (B : Channel 0) (i : B.index) :
    Tendsto (fun a => surface 0 a (B.basis i)/ |a|) (𝓝[≠] 0)
      (𝓝 (witness (B.basis i)/B.eigenvalue i)) := by
  let x := B.basis i
  let c := B.eigenvalue i
  have hc : c≠0 := (eigen_pos B i).ne'
  have he : neutralGreenOperator x=c • x := by
    simpa only [shiftedGreen,dif_pos rfl] using B.eigenvector i
  refine ((contact_deriv x).div_const c).congr' ?_
  filter_upwards with a
  rw [surface,←integral_div,←integral_div]
  apply integral_congr_ae
  filter_upwards [neutralGreenOperator_coe x,Lp.coeFn_smul c x] with r hr hs
  rw [←hr,he,hs,Pi.smul_apply,smul_eq_mul]
  change _=gap 0 a r 0*x r/ |a|
  field_simp

theorem F_even (b : ℝ) : F (-b)=F b := by simp [F,price,drop]

theorem loss_sq_small :
    Tendsto (fun a => (F 0-F a)^2/ |a|) (𝓝[≠] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun a => scale a^(1/3:ℝ)) 0 :=
    ContinuousAt.rpow_const (by unfold scale;fun_prop) (Or.inr (by norm_num))
  have hh : Tendsto (fun a => scale a^(1/3:ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [scale,Real.zero_rpow] using hc.tendsto
  have h := tendsto_nhdsWithin_of_tendsto_nhds (s:={(0:ℝ)}ᶜ)
    (((hh.mul (scaled_gamma.pow 2)).const_mul (1/150:ℝ)))
  rw [zero_mul,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [small] with a ha
  have hp := abs_pos.mpr ha.1
  have hq : 0<scale a := by unfold scale;positivity
  rw [scaled_loss ha.1,mul_pow,mul_pow,←rpow_mul_natCast hq.le,
    show (2/3:ℝ)*(↑(2:ℕ))=1/3+1 by norm_num,rpow_add_one hq.ne']
  field_simp
  unfold scale
  ring

end UV.AxialGreen
