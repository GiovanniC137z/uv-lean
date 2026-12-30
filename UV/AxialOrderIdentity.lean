import UV.AxialOrderStrip

/-! A Gram identity for the *difference* of the two radial Green operators. -/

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


theorem kernel_order_id (d b : ℝ) (hr : r∈J) (hs : s∈J) :
    (|b| - |d|)*(K d r s-K b r s) =
      (|b| + |d|)*(∫ v,diff d b v r*diff d b v s) + gap d b r 0*gap d b s 0 := by
  let V := Ioc (0:ℝ) (min (collarDepth r) (collarDepth s))
  have hK (a : ℝ) : (∫ v in V,wave a r v*wave a s v)=K a r s := by
    rw [←gram a hr hs,phi_prod,integral_indicator measurableSet_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    dsimp only [wave,strip]
    rw [mul_mul_mul_comm,←exp_add]
    ring_nf
  have hi (a : ℝ) : IntegrableOn (fun v => wave a r v*wave a s v) V :=
    ContinuousOn.integrableOn_Icc (by unfold wave;fun_prop) |>.mono_set Ioc_subset_Icc_self
  have hd : IntegrableOn (fun v => gap d b r v*gap d b s v) V :=
    ContinuousOn.integrableOn_Icc (by unfold gap wave;fun_prop) |>.mono_set Ioc_subset_Icc_self
  have hw : IntegrableOn (fun v => wave d r v*wave d s v-wave b r v*wave b s v) V :=
    (hi d).sub (hi b)
  have h := gap_integral d b hr hs
  rw [integral_sub (hd.const_mul _) (hw.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub (hi d) (hi b),hK,hK] at h
  rw [diff_product,integral_indicator measurableSet_Ioc]
  linarith only [h]

theorem diff_bound (d b v r : ℝ) : |diff d b v r|≤phi 0 v r := by
  rw [diff,abs_le]
  exact ⟨by linarith [phi_nn d v r,phi_zero b v r],by linarith [phi_nn b v r,phi_zero d v r]⟩

variable (d b : ℝ) (f : RealRadialL2)
def mixed (q : (ℝ×ℝ)×ℝ) :=
  (diff d b q.2 q.1.1*diff d b q.2 q.1.2)*(f q.1.1*f q.1.2)

theorem mixed_meas : Measurable (mixed d b f) := by
  have hm (x : (ℝ×ℝ)×ℝ → ℝ) (hx : Measurable x) :
      Measurable (fun p => diff d b p.2 (x p)) :=
    (phi_meas d measurable_snd hx).sub (phi_meas b measurable_snd hx)
  exact ((hm _ (measurable_fst.comp measurable_fst)).mul (hm _ (measurable_snd.comp measurable_fst))).mul
    (((Lp.stronglyMeasurable f).measurable.comp (measurable_fst.comp measurable_fst)).mul
    ((Lp.stronglyMeasurable f).measurable.comp (measurable_snd.comp measurable_fst)))

theorem mixed_int : Integrable (mixed d b f) ((radialMeasure.prod μ).prod volume) := by
  apply (triple_int 0 f f).mono (mixed_meas d b f).aestronglyMeasurable
  filter_upwards with p
  simp only [mixed,triple,Real.norm_eq_abs,abs_mul,abs_of_nonneg (phi_nn ..)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (diff_bound ..) (diff_bound ..) (abs_nonneg _) (phi_nn ..)) (by positivity)

end UV.AxialGreen
