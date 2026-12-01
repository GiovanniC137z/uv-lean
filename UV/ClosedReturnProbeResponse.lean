import UV.ClosedReturnLaplaceMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Two real transverse probe insertions in the positive closed-return
Laplace representation, including subtraction of the zero-source term. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory Filter Set
variable {Ω : Type*} [MeasurableSpace Ω]

def connectedProbe (μ : Measure Ω) (Y L : Ω → ℝ) (e source : ℝ) : ℝ :=
  (∫ ω, exp (-(e^2*Y ω))*cos (source*(e*L ω)) ∂μ) - positiveTransform μ (fun _ => 1) Y (e^2)

/-- The zero-source subtraction drops out after two probe derivatives.
Only the second moment of the probe is required. -/
theorem connected_probe_second (μ : Measure Ω) [IsFiniteMeasure μ] (Y L : Ω → ℝ)
    (mY : Measurable Y) (mL : Measurable L) (hY : ∀ᵐ ω ∂μ, 0≤Y ω)
    (h₂ : Integrable (fun ω => L ω^2) μ) (e : ℝ) :
    iteratedDeriv 2 (connectedProbe μ Y L e) 0 =
      -(e^2)*positiveTransform μ (fun ω => L ω^2) Y (e^2) := by
  let D := fun ω => exp (-(e^2*Y ω))
  let k := fun ω => e*L ω
  let F := fun t ω => D ω*cos (t*k ω)
  let A := fun t ω => -(D ω*sin (t*k ω))*k ω
  let B := fun t ω => -(D ω*cos (t*k ω))*k ω^2
  have mk : Measurable k := mL.const_mul _
  have md : Measurable D := (mY.const_mul _).neg.exp
  have cap : ∀ᵐ ω ∂μ, ‖D ω‖≤1 := hY.mono fun ω h => by
    change ‖exp (-(e^2*Y ω))‖ ≤ 1; rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) h))
  have trig {f : ℝ → ℝ} (bound : ∀ t, |f t|≤1) (t : ℝ) :
      ∀ᵐ ω ∂μ, ‖D ω*f (t*k ω)‖ ≤ 1 := cap.mono fun ω h => by
    rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) (bound _)
  have ik₂ : Integrable (fun ω => k ω^2) μ := by simpa [k,mul_pow] using h₂.const_mul (e^2)
  have ik : Integrable (fun ω => ‖k ω‖) μ := ((integrable_const (1:ℝ)).add ik₂).mono'
    mk.norm.aestronglyMeasurable (.of_forall fun ω => by
      rw [norm_norm,Real.norm_eq_abs]; change |k ω| ≤ 1+k ω^2
      nlinarith [sq_nonneg (|k ω|-1),sq_abs (k ω)])
  have aBound (ω : Ω) (c : ‖D ω‖≤1) (t : ℝ) : ‖A t ω‖≤‖k ω‖ := by
    simp only [A,norm_mul,norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ c (norm_nonneg _) (abs_sin_le_one _))
  have bBound (ω : Ω) (c : ‖D ω‖≤1) (t : ℝ) : ‖B t ω‖≤k ω^2 := by
    simp only [B,norm_mul,norm_neg,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (mul_le_one₀ c (norm_nonneg _) (abs_cos_le_one _))
  have df t : HasDerivAt (fun s => ∫ ω,F s ω ∂μ) (∫ ω,A t ω ∂μ) t := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=A) (bound:=fun ω => ‖k ω‖)
      (by norm_num : (0:ℝ)<1) (.of_forall fun _ => by dsimp [F]; fun_prop)
      ((integrable_const (1:ℝ)).mono' (by dsimp [F]; fun_prop) (trig abs_cos_le_one t))
      (by dsimp [A]; fun_prop) (cap.mono fun ω h s _ => aBound ω h s) ik _).2
    apply ae_of_all; intro ω s _
    convert (((hasDerivAt_id s).mul_const (k ω)).cos.const_mul (D ω)) using 1
    dsimp [F,A]
    ring
  have da : HasDerivAt (fun s => ∫ ω,A s ω ∂μ) (∫ ω,B 0 ω ∂μ) 0 := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=A) (F':=B) (bound:=fun ω => k ω^2)
      (by norm_num : (0:ℝ)<1) (.of_forall fun _ => by dsimp [A]; fun_prop)
      (ik.mono' (by dsimp [A]; fun_prop) (cap.mono fun ω h => aBound ω h 0))
      (by dsimp [B]; fun_prop) (cap.mono fun ω h s _ => bBound ω h s) ik₂ _).2
    apply ae_of_all; intro ω s _
    convert (((((hasDerivAt_id s).mul_const (k ω)).sin.const_mul (D ω)).neg).mul_const (k ω)) using 1
    dsimp [A,B]
    ring
  have first : deriv (connectedProbe μ Y L e) = fun s => ∫ ω,A s ω ∂μ :=
    funext fun s => ((df s).sub_const _).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,first,da.deriv]
  unfold positiveTransform
  rw [←integral_const_mul]
  apply integral_congr_ae; apply ae_of_all; intro ω; simp [B,D,k]; ring

end UV.ClosedReturn
