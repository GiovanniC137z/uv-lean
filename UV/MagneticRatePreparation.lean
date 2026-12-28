import UV.MagneticRateBands

/-! Use arbitrary positive trace-class preparations, presented as
positive summable mixtures of unit vectors. The vectors need not be
normal eigenmodes. No dependence of the preparation on b is allowed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open private unit_entry from UV.MagneticPreparation

variable (m : Medium) {ι : Type*} {p : ι → ℝ} {v : ι → ModeSpace}

theorem read_quadratic {t : ℝ} (ht : 0<t) (hs : Summable p) (hv : ∀ i, ‖v i‖=1) :
    Tendsto (fun b : ℝ => prepared p v (lossOp m b t) / b^2) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic * prepared p v (normalModeHeat t))) := by
  have smul (a : ℝ) (A : NOp) : prepared p v (a • A) = a * prepared p v A := by
    unfold prepared
    rw [←tsum_mul_left]
    apply tsum_congr
    intro i
    rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
      Complex.re_ofReal_mul,mul_left_comm]
  have lim := horizontal_quadratic m ht
  let M := ‖scalarMagneticQuadratic • normalModeHeat t‖ + 1
  have h : Tendsto (fun b : ℝ => prepared p v ((b^2)⁻¹ • lossOp m b t)) (𝓝[≠] 0)
      (𝓝 (prepared p v (scalarMagneticQuadratic • normalModeHeat t))) := by
    apply tendsto_tsum_of_dominated_convergence (hs.norm.mul_right M)
    · intro i
      have he : Continuous (fun A : NOp => p i * (⟪v i,A (v i)⟫_ℂ).re) := by fun_prop
      exact he.continuousAt.tendsto.comp lim
    filter_upwards [lim.norm.eventually (gt_mem_nhds (lt_add_one _))] with b hb i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((unit_entry _ _ (hv i)).trans (le_of_lt hb)) (norm_nonneg _)
  simpa only [smul,div_eq_inv_mul] using h


theorem prepared_coefficient (hs : Summable p) (hp : ∀ i,0≤p i) (hn : ∃ i,0<p i)
    (hv : ∀ i, ‖v i‖=1) {T : ℝ} (hT : 0<T) :
    (∀ t : ℝ, 0<t → Tendsto (fun b => prepared p v (lossOp m b t)/b^2) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic * prepared p v (normalModeHeat t)))) ∧
    ¬IntegrableOn (fun t => scalarMagneticQuadratic * prepared p v (normalModeHeat t)/t)
      (Ioc 0 T) := by
  exact ⟨fun _ ht => read_quadratic m ht hs hv,normalMode_divergence hs hp hn hv hT⟩

end UV.HorizontalField
