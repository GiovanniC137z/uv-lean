import UV.PowerKernelMeasure
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The matched principal continuation of the positive gamma kernel.
Integer exponents give poles with their exact order. The two actual
negative-axis limits of a nonintegral inverse power are also evaluated. -/

noncomputable section
open Complex Filter Set Metric
open scoped Topology

namespace UV

def principalInversePower (ν : ℝ) (z : ℂ) : ℂ := z ^ (-(ν : ℂ))

def powerKernelContinuation (b ν : ℝ) (z : ℂ) : ℂ :=
  principalInversePower ν (1 + z / (b : ℂ))

theorem powerKernelContinuation_matches_laplace {b ν x : ℝ}
    (hb : 0 < b) (hν : 0 < ν) (hx : 0 ≤ x) :
    powerKernelContinuation b ν (x : ℂ) =
      (laplace (powerKernelMeasure b ν) x : ℂ) := by
  rw [powerKernel_laplace hb hν hx]
  rw [Complex.ofReal_cpow (show 0 ≤ 1 + x / b by positivity)]
  simp only [powerKernelContinuation, principalInversePower,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_neg]

theorem powerKernelContinuation_analytic {b ν : ℝ} {z : ℂ}
    (hz : 1 + z / (b : ℂ) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (powerKernelContinuation b ν) z := by
  have ha : AnalyticAt ℂ (fun w : ℂ => 1 + w / (b : ℂ)) z := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact ha.cpow analyticAt_const hz

theorem powerKernelContinuation_integer (b : ℝ) (n : ℕ) :
    powerKernelContinuation b (n : ℝ) =
      fun z : ℂ => ((1 + z / (b : ℂ)) ^ n)⁻¹ := by
  funext z
  simp only [powerKernelContinuation, principalInversePower,
    Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast]

theorem powerKernel_affine_order {b : ℝ} (hb : 0 < b) :
    analyticOrderAt (fun z : ℂ => 1 + z / (b : ℂ)) (-(b : ℂ)) = 1 := by
  have ha : AnalyticAt ℂ (fun z : ℂ => 1 + z / (b : ℂ)) (-(b : ℂ)) := by
    simp only [div_eq_mul_inv]
    fun_prop
  apply ha.analyticOrderAt_eq_natCast.mpr
  refine ⟨fun _ => (b : ℂ)⁻¹, analyticAt_const,
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'), ?_⟩
  apply Eventually.of_forall
  intro z
  simp only [pow_one, smul_eq_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hb.ne']
  ring

theorem powerKernel_integer_meromorphic (b : ℝ) (n : ℕ) (z : ℂ) :
    MeromorphicAt (powerKernelContinuation b (n : ℝ)) z := by
  rw [powerKernelContinuation_integer]
  have ha : AnalyticAt ℂ (fun w : ℂ => 1 + w / (b : ℂ)) z := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact (ha.pow n).meromorphicAt.inv

theorem powerKernel_integer_pole_order {b : ℝ} (hb : 0 < b) (n : ℕ) :
    meromorphicOrderAt (powerKernelContinuation b (n : ℝ)) (-(b : ℂ)) =
      -(n : WithTop ℤ) := by
  have ha : AnalyticAt ℂ (fun z : ℂ => 1 + z / (b : ℂ)) (-(b : ℂ)) := by
    simp only [div_eq_mul_inv]
    fun_prop
  rw [powerKernelContinuation_integer]
  change meromorphicOrderAt (((fun z : ℂ => 1 + z / (b : ℂ)) ^ n)⁻¹) (-(b : ℂ)) = _
  rw [meromorphicOrderAt_inv, meromorphicOrderAt_pow ha.meromorphicAt,
    ha.meromorphicOrderAt_eq, powerKernel_affine_order hb]
  simp

theorem powerKernel_integer_pole {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    meromorphicOrderAt (powerKernelContinuation b (n : ℝ)) (-(b : ℂ)) < 0 := by
  rw [powerKernel_integer_pole_order hb]
  change ((-(n : ℤ) : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
  exact WithTop.coe_lt_coe.mpr (by omega)

theorem principalInversePower_upper_rim (ν : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ => principalInversePower ν (-(d : ℂ) + (ε : ℂ) * I))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (((Real.log d : ℂ) + Real.pi * I) * (-(ν : ℂ))))) := by
  have hp : Tendsto (fun ε : ℝ => -(d : ℂ) + (ε : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(d : ℂ))) := by
    have h : Continuous (fun ε : ℝ => -(d : ℂ) + (ε : ℂ) * I) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpw : Tendsto (fun ε : ℝ => -(d : ℂ) + (ε : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (-(d : ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hp, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa using (show 0 < ε from hε).le
  have hlog := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (show (-(d : ℂ)).re < 0 by simpa using neg_neg_of_pos hd)
    (by simp : (-(d : ℂ)).im = 0)).comp hpw
  have h := Complex.continuous_exp.continuousAt.tendsto.comp (hlog.mul_const (-(ν : ℂ)))
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Complex.exp (Complex.log (-(d : ℂ) + (ε : ℂ) * I) * (-(ν : ℂ))) =
        principalInversePower ν (-(d : ℂ) + (ε : ℂ) * I) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply (Complex.cpow_def_of_ne_zero ?_ _).symm
    intro hz
    have hi := congrArg Complex.im hz
    simp at hi
    exact (ne_of_gt (show 0 < ε from hε)) hi
  simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    using h.congr' he

theorem principalInversePower_lower_rim (ν : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ => principalInversePower ν (-(d : ℂ) - (ε : ℂ) * I))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (((Real.log d : ℂ) - Real.pi * I) * (-(ν : ℂ))))) := by
  have hp : Tendsto (fun ε : ℝ => -(d : ℂ) - (ε : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(d : ℂ))) := by
    have h : Continuous (fun ε : ℝ => -(d : ℂ) - (ε : ℂ) * I) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpw : Tendsto (fun ε : ℝ => -(d : ℂ) - (ε : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | z.im < 0}] (-(d : ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hp, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa using neg_neg_of_pos (show 0 < ε from hε)
  have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (show (-(d : ℂ)).re < 0 by simpa using neg_neg_of_pos hd)
    (by simp : (-(d : ℂ)).im = 0)).comp hpw
  have h := Complex.continuous_exp.continuousAt.tendsto.comp (hlog.mul_const (-(ν : ℂ)))
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Complex.exp (Complex.log (-(d : ℂ) - (ε : ℂ) * I) * (-(ν : ℂ))) =
        principalInversePower ν (-(d : ℂ) - (ε : ℂ) * I) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply (Complex.cpow_def_of_ne_zero ?_ _).symm
    intro hz
    have hi := congrArg Complex.im hz
    simp at hi
    exact (ne_of_gt (show 0 < ε from hε)) hi
  simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    using h.congr' he

theorem principalInversePower_rims_ne {ν : ℝ}
    (hν : ∀ n : ℤ, ν ≠ (n : ℝ)) (d : ℝ) :
    Complex.exp (((Real.log d : ℂ) + Real.pi * I) * (-(ν : ℂ))) ≠
      Complex.exp (((Real.log d : ℂ) - Real.pi * I) * (-(ν : ℂ))) := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hi := congrArg Complex.im hn
  simp at hi
  have hprod : (ν + (n : ℝ)) * Real.pi = 0 := by nlinarith
  have heq := (mul_eq_zero.mp hprod).resolve_right Real.pi_ne_zero
  apply hν (-n)
  push_cast
  linarith

end UV
