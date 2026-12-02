import UV.StableBranchNonmeromorphic
import UV.EvenDescent

/-! The actual normalized line numerator below, at and above its timelike
kernel branch point. Both over-threshold rim phases are limits of the
finite complex argument, and the coincident pole is nonmeromorphic. -/

noncomputable section
open Complex Filter Set
open scoped Topology

namespace UV

def shellKernelNumerator (a M : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((a * M : ℝ) : ℂ) *
    Complex.exp (-(a : ℂ) * principalSqrt (((M ^ 2 : ℝ) : ℂ) - z))

def shellScalarLine (a M m : ℝ) (z : ℂ) : ℂ :=
  shellKernelNumerator a M z / (z - ((m ^ 2 : ℝ) : ℂ))

theorem shellKernelNumerator_below (a M s : ℝ) (hs : s ≤ M ^ 2) :
    shellKernelNumerator a M (s : ℂ) =
      (Real.exp (a * (M - Real.sqrt (M ^ 2 - s))) : ℂ) := by
  unfold shellKernelNumerator
  rw [← Complex.ofReal_sub, principalSqrt_ofReal (sub_nonneg.mpr hs),
    ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem shellKernelNumerator_nonzero (a M : ℝ) (z : ℂ) :
    shellKernelNumerator a M z ≠ 0 := by
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem shellKernelNumerator_holomorphic_below (a M : ℝ) {s : ℝ} (hs : s < M ^ 2) :
    DifferentiableAt ℂ (shellKernelNumerator a M) (s : ℂ) := by
  have hsqrt : DifferentiableAt ℂ principalSqrt (((M ^ 2 : ℝ) : ℂ) - (s : ℂ)) := by
    apply principalSqrt_differentiableAt
    simpa only [Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr hs
  exact (((hsqrt.comp (s : ℂ) ((differentiableAt_const _).sub differentiableAt_id)).const_mul
      (-(a : ℂ))).cexp).const_mul (Complex.exp ((a * M : ℝ) : ℂ))

theorem electron_shell_weight (a M m : ℝ) (hbelow : m ^ 2 < M ^ 2) :
    shellKernelNumerator a M ((m ^ 2 : ℝ) : ℂ) =
      (Real.exp (a * (M - Real.sqrt (M ^ 2 - m ^ 2))) : ℂ) ∧
      DifferentiableAt ℂ (shellKernelNumerator a M) ((m ^ 2 : ℝ) : ℂ) ∧
      shellKernelNumerator a M ((m ^ 2 : ℝ) : ℂ) ≠ 0 :=
  ⟨shellKernelNumerator_below a M (m ^ 2) hbelow.le,
    shellKernelNumerator_holomorphic_below a M hbelow, shellKernelNumerator_nonzero a M _⟩

theorem electron_shell_weight_not_one {a M m : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hm : 0 < m ^ 2) (hbelow : m ^ 2 < M ^ 2) :
    shellKernelNumerator a M ((m ^ 2 : ℝ) : ℂ) ≠ 1 := by
  rw [shellKernelNumerator_below a M (m ^ 2) hbelow.le]
  have hs : Real.sqrt (M ^ 2 - m ^ 2) < M := (Real.sqrt_lt' hM).mpr (by linarith)
  have he : 1 < Real.exp (a * (M - Real.sqrt (M ^ 2 - m ^ 2))) :=
    Real.one_lt_exp_iff.mpr (mul_pos ha (sub_pos.mpr hs))
  intro hh
  have hr := congrArg Complex.re hh
  simp only [Complex.ofReal_re, Complex.one_re] at hr
  linarith

theorem photon_shell_weight (a : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    shellKernelNumerator a M 0 = 1 := by
  have hh := shellKernelNumerator_below a M 0 (sq_nonneg M)
  simpa [Real.sqrt_sq hM] using hh

theorem shellKernelNumerator_rim (a M : ℝ) {s η : ℝ}
    (hs : M ^ 2 ≤ s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => shellKernelNumerator a M
      ((s : ℂ) + Complex.I * (η * ε : ℝ))) (𝓝[>] 0)
      (𝓝 (Complex.exp ((a * M : ℝ) : ℂ) *
        Complex.exp (Complex.I * (η * a * Real.sqrt (s - M ^ 2) : ℝ)))) := by
  have hh := (stable_half_coefficient_rim a (sub_nonneg.mpr hs) hη).const_mul
    (Complex.exp ((a * M : ℝ) : ℂ))
  convert hh using 1
  funext ε
  unfold shellKernelNumerator
  congr 3
  push_cast
  ring

theorem shellScalarLine_at_branch_point (a M : ℝ) (w : ℂ) :
    shellScalarLine a M M (((M ^ 2 : ℝ) : ℂ) + w) =
      Complex.exp ((a * M : ℝ) : ℂ) * masslessStableCoefficient a w := by
  unfold shellScalarLine shellKernelNumerator masslessStableCoefficient
  rw [add_sub_cancel_left, show ((M ^ 2 : ℝ) : ℂ) - (((M ^ 2 : ℝ) : ℂ) + w) = -w by ring]
  ring

theorem shellScalarLine_branch_not_meromorphic {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ¬ MeromorphicAt (shellScalarLine a M M) ((M ^ 2 : ℝ) : ℂ) := by
  rintro ⟨n, hn⟩
  apply masslessStableCoefficient_not_meromorphicAt ha
  refine ⟨n, ?_⟩
  have hshift : AnalyticAt ℂ (fun w : ℂ => ((M ^ 2 : ℝ) : ℂ) + w) 0 :=
    analyticAt_const.add analyticAt_id
  have hn' : AnalyticAt ℂ (fun z : ℂ => (z - ((M ^ 2 : ℝ) : ℂ)) ^ n •
      shellScalarLine a M M z) (((M ^ 2 : ℝ) : ℂ) + 0) := by simpa using hn
  have hc : AnalyticAt ℂ (fun _ : ℂ => (Complex.exp ((a * M : ℝ) : ℂ))⁻¹) 0 :=
    analyticAt_const
  have hh := hc.mul (hn'.comp hshift)
  convert hh using 1
  funext w
  simp only [Function.comp_def, Pi.mul_apply, sub_zero, add_sub_cancel_left, shellScalarLine_at_branch_point,
    smul_eq_mul]
  field_simp [Complex.exp_ne_zero]

end UV
