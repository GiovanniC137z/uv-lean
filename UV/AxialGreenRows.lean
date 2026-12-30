import UV.AxialGreenColumns

/-! Square-integrable Gram factors and the uniform bound by the neutral Green kernel. -/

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

theorem phi_meas {X : Type*} [MeasurableSpace X] {x y : X → ℝ}
    (d : ℝ) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun s => phi d (x s) (y s)) := by
  unfold phi collarDepth
  apply Measurable.ite _ (by fun_prop) measurable_const
  exact (measurableSet_lt measurable_const hx).inter (measurableSet_le hx (by fun_prop))

theorem phi_mem (d v : ℝ) : MemLp (phi d v) 2 μ := by
  apply MemLp.of_bound (phi_meas d measurable_const measurable_id').aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (phi_nn ..)]
  exact phi_le _ _ hr

def column (d v : ℝ) : RealRadialL2 := (phi_mem d v).toLp _
theorem column_coe (d v : ℝ) : ∀ᵐ r ∂μ,column d v r = phi d v r := (phi_mem _ _).coeFn_toLp

theorem pair_formula (d v : ℝ) (f : RealRadialL2) :
    ⟪column d v,f⟫_ℝ = ∫ r,phi d v r*f r ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [column_coe d v] with r hr
  rw [hr,real_inner_comm]
  rfl

theorem phi_zero (d v r : ℝ) : phi d v r ≤ phi 0 v r := by
  unfold phi
  split
  next h =>
    simp only [abs_zero,neg_zero,zero_mul,exp_zero,mul_one]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (sub_nonneg.mpr h.2)))
  exact le_rfl

theorem K_nn (d : ℝ) (hr : r∈J) (hs : s∈J) : 0≤K d r s := by
  rw [←gram d hr hs]
  exact integral_nonneg fun v => mul_nonneg (phi_nn ..) (phi_nn ..)

theorem K_le (d : ℝ) (hr : r∈J) (hs : s∈J) : K d r s ≤ 1 := by
  apply le_trans _ (neutralGreen_bounds hr hs).2
  rw [←K_zero hr.1 hs.1,←gram d hr hs,←gram 0 hr hs]
  exact integral_mono (gram_int ..) (gram_int ..) fun v =>
    mul_le_mul (phi_zero ..) (phi_zero ..) (phi_nn ..) (phi_nn ..)

theorem Gmeas (d : ℝ) : Measurable (fun p : ℝ×ℝ => K d p.1 p.2) := by
  unfold K profile collarDepth
  by_cases h : d=0
  · simp only [if_pos h];fun_prop
  simp only [if_neg h]
  fun_prop

end UV.AxialGreen
