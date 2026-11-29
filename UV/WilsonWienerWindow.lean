import UV.ContinueWilsonLengthFourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.PoissonSummation

/-! An actual absolutely convergent Fourier representation of the
reciprocal hop length on the allowed interval. The angular length is h
and its unit-circle coordinate is x=h/(2π). -/

noncomputable section
open Real Set Filter MeasureTheory Asymptotics AddCircle
open scoped ContDiff SchwartzMap FourierTransform Topology Asymptotics
namespace UV

private def lengthBump : ContDiffBump (3/(4*π) : ℝ) :=
  ⟨1/(4*π),1/(2*π),by positivity, by apply one_div_lt_one_div_of_lt (by positivity); linarith [pi_pos]⟩

private def lengthReciprocal (x : ℝ) : ℂ := (lengthBump x : ℂ) * ((2*π*x : ℝ) : ℂ)⁻¹

private theorem lengthBump_support : Function.support (⇑lengthBump : ℝ → ℝ) ⊆ Ioo (1/(4*π)) (5/(4*π)) := by
  rw [lengthBump.support_eq,Real.ball_eq_Ioo]
  convert Subset.rfl using 1
  dsimp [lengthBump]
  congr 1 <;> field_simp <;> ring

private theorem lengthReciprocal_support : Function.support lengthReciprocal ⊆ Ioo (0:ℝ) 1 := by
  intro x hx
  have h : x ∈ Function.support (⇑lengthBump : ℝ → ℝ) := by
    contrapose! hx
    simp [lengthReciprocal,Function.notMem_support.mp hx,Function.mem_support]
  obtain ⟨hl,hu⟩ := lengthBump_support h
  exact ⟨(by positivity : 0 < 1/(4*π)).trans hl,hu.trans (by
    apply (div_lt_one (by positivity)).mpr; linarith [pi_gt_three])⟩

private theorem lengthReciprocal_smooth : ContDiff ℝ ∞ lengthReciprocal := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have he : lengthReciprocal =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (by positivity : (0:ℝ)<1/(4*π))] with y hy
      have h : y ∉ Function.support (⇑lengthBump : ℝ → ℝ) := fun hh => (not_lt_of_ge hy.le) (lengthBump_support hh).1
      simp [lengthReciprocal,Function.notMem_support.mp h]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · unfold lengthReciprocal
    apply (Complex.ofRealCLM.contDiff.comp lengthBump.contDiff).contDiffAt.mul
    apply ContDiffAt.inv
    · apply Complex.ofRealCLM.contDiff.contDiffAt.comp
      exact contDiffAt_const.mul contDiffAt_id
    · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hx)

private theorem lengthReciprocal_on_box {h : ℝ} (hh : h ∈ Icc (1:ℝ) 2) :
    lengthReciprocal (h/(2*π)) = (h:ℂ)⁻¹ := by
  have hin : h/(2*π) ∈ Metric.closedBall (3/(4*π)) lengthBump.rIn := by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(1/(4*π)) ≤ _ ∧ _ ≤ 1/(4*π)
    constructor <;> field_simp <;> linarith [hh.1,hh.2]
  rw [lengthReciprocal,lengthBump.one_of_mem_closedBall hin, Complex.ofReal_one,one_mul,
    show 2*π*(h/(2*π)) = h by field_simp]

/-- A single Schwartz window supplies coefficients independent of the
charged momentum. Evaluating its periodization at the physical length
recovers exactly 1/h for every allowed h. -/
theorem wilson_wiener_reciprocal_window :
    ∃ c : ℤ → ℂ, Summable (fun n => ‖c n‖) ∧
      ∀ h ∈ Icc (1:ℝ) 2, HasSum (fun n => c n * fourier n ((h/(2*π):ℝ) : UnitAddCircle)) (h:ℂ)⁻¹ := by
  have compact : HasCompactSupport lengthReciprocal := HasCompactSupport.intro isCompact_Icc
    (fun x hx => Function.notMem_support.mp (fun hh => hx (Ioo_subset_Icc_self (lengthReciprocal_support hh))))
  let f := compact.toSchwartzMap lengthReciprocal_smooth
  let F := SchwartzMap.fourierTransformCLM ℝ f
  let c := fun n : ℤ => F (n:ℝ)
  have decay := (F.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
  have sc : Summable c := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) decay
  refine ⟨c,sc.norm,?_⟩
  intro h hh
  let x := h/(2*π)
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨div_pos (zero_lt_one.trans_le hh.1) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith [hh.2, pi_gt_three])⟩
  have sum := f.tsum_eq_tsum_fourierIntegral x
  have single (n : ℤ) (hn : n ≠ 0) : f (x+n) = 0 := by
    apply Function.notMem_support.mp
    intro hh'
    obtain ⟨hl,hu⟩ := lengthReciprocal_support hh'
    rcases lt_or_gt_of_ne hn with hn|hn
    · have h1 : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith [hx.2]
    · have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith [hx.1]
  rw [tsum_eq_single 0 single,Int.cast_zero,add_zero] at sum
  have hc : Summable (fun n => c n * fourier n (x:UnitAddCircle)) := by
    apply Summable.of_norm
    simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using sc.norm
  rw [←lengthReciprocal_on_box hh]
  change HasSum _ (f x)
  rw [sum]
  exact hc.hasSum

end UV
