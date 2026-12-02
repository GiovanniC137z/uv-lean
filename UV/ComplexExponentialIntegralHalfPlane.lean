import UV.ComplexExponentialIntegral
import UV.GaussianWidthRepresentation

/-! Agreement of the principal finite-part definition with the source's
positive-half-plane integral, by an actual analytic identity theorem. -/

noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped Topology

namespace UV

def complexE1HalfPlaneIntegral (z : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi 1, Complex.exp (-z * (u : ℂ)) / (u : ℂ)

theorem complexE1HalfPlaneIntegral_holomorphic :
    AnalyticOnNhd ℂ complexE1HalfPlaneIntegral {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ hopen
  apply holomorphy_from_local_graph_majorants hopen
    (fun z _ => by apply Measurable.aestronglyMeasurable; fun_prop)
  · exact Eventually.of_forall (fun u => by fun_prop)
  · intro c hc
    have hcp : 0 < c.re := hc
    have hball : ∀ z ∈ ball c (c.re / 2), c.re / 2 < z.re := by
      intro z hz
      have hn : ‖z - c‖ < c.re / 2 := by simpa only [mem_ball, dist_eq_norm] using hz
      have ha := Complex.abs_re_le_norm (z - c)
      simp only [Complex.sub_re] at ha
      have hlo := (abs_le.mp ha).1
      linarith
    refine ⟨c.re / 2, by positivity, fun z hz => lt_trans (by positivity) (hball z hz),
      fun u => Real.exp (-(c.re / 2) * u),
      integrableOn_exp_mul_Ioi (by linarith) 1, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro z hz
    have hu1 : 1 < u := hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu1
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    calc
      _ ≤ Real.exp (-(c.re / 2) * u) / u := by
        apply div_le_div_of_nonneg_right _ hu0.le
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (neg_le_neg (hball z hz).le) hu0.le
      _ ≤ _ := div_le_self (Real.exp_nonneg _) hu1.le

theorem complexE1HalfPlaneIntegral_real {s : ℝ} (hs : 0 < s) :
    complexE1HalfPlaneIntegral (s : ℂ) = (exponentialIntegral s : ℂ) := by
  unfold complexE1HalfPlaneIntegral
  have he : (fun u : ℝ => Complex.exp (-(s : ℂ) * (u : ℂ)) / (u : ℂ)) =
      (fun u : ℝ => ((Real.exp (-u * s) / u : ℝ) : ℂ)) := by
    funext u
    push_cast
    congr 2
    ring
  rw [he, integral_complex_ofReal, exponentialIntegral_scaled_tail hs]
  simp only [mul_one]

theorem complexExponentialIntegral_positive_half_plane {z : ℂ} (hz : 0 < z.re) :
    complexExponentialIntegral z =
      ∫ u : ℝ in Ioi 1, Complex.exp (-z * (u : ℂ)) / (u : ℂ) := by
  have hc : Convex ℝ {z : ℂ | 0 < z.re} :=
    (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hf : AnalyticOnNhd ℂ complexExponentialIntegral {z : ℂ | 0 < z.re} :=
    complexExponentialIntegral_holomorphic.mono (fun _ h => Or.inl h)
  let u (n : ℕ) : ℂ := ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have ht : Tendsto u atTop (𝓝 (1 : ℂ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ))
    simpa only [add_zero, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have hmem (n : ℕ) : u n ∈
      {z : ℂ | complexExponentialIntegral z = complexE1HalfPlaneIntegral z} \ {(1 : ℂ)} := by
    refine ⟨?_, ?_⟩
    · exact (complexExponentialIntegral_real (by positivity)).trans
        (complexE1HalfPlaneIntegral_real (by positivity)).symm
    · simp only [mem_singleton_iff, u]
      intro he
      have hr := congrArg Complex.re he
      simp only [Complex.ofReal_re, Complex.one_re] at hr
      have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact (hf.eqOn_of_preconnected_of_mem_closure complexE1HalfPlaneIntegral_holomorphic
    hc.isPreconnected (by norm_num) (mem_closure_of_tendsto ht (Eventually.of_forall hmem))) hz

end UV
