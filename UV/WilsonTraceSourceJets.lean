import UV.WilsonProperSource
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Real source jets of the per-unit-volume charged trace log. The sum runs
over all positive lengths with the original λ^N/N and closing density. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology Matrix.Norms.L2Operator
namespace UV.WilsonRelative
variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Total line integral on the closed polygon, evaluated before the exponential. -/
def circulation (A : WilsonContinuousConnection) (d : Fin n → OSFourSpace) : ℝ :=
  ∑ j, wilsonLineIntegral A (wilsonFiniteStart (wilsonReturnSteps d) j) (wilsonReturnSteps d j)

private theorem circulation_cont (A : WilsonContinuousConnection) :
    Continuous (circulation (n:=n) A) := by
  apply continuous_finset_sum
  intro j _
  have h : Continuous (fun d : Fin n → OSFourSpace => wilsonFiniteStart (wilsonReturnSteps d) j) := by
    unfold wilsonFiniteStart
    apply continuous_finset_sum
    intro k _
    split <;> first | exact wilson_return_step_continuous _ | exact continuous_const
  unfold wilsonLineIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp only [Function.uncurry]
  exact (A.continuous.comp ((h.comp continuous_fst).add
    (continuous_snd.smul ((wilson_return_step_continuous _).comp continuous_fst)))).clm_apply
      ((wilson_return_step_continuous _).comp continuous_fst)

private theorem circulation_bound (A : WilsonContinuousConnection) (ha : ∀ x, ‖A x‖ ≤ 1)
    (d : Fin n → OSFourSpace) : ‖circulation A d‖ ≤ wilsonReturnPerimeter d := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  let z := wilsonReturnSteps d j
  let x := wilsonFiniteStart (wilsonReturnSteps d) j
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(1:ℝ)) (C:=‖z‖)
    (f:=fun s => A (x+s • z) z) (fun s _ => ((A _).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg z) (ha _)))
  simpa [wilsonLineIntegral,x,z] using h

private abbrev law (L : ℝ) (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι) (n : ℕ) :=
  Measure.pi (fun _ : Fin n => wilsonDisplacementMeasure L T)

def traceJet (L lam : ℝ) (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι)
    (A : WilsonContinuousConnection) (k : ℕ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, ((lam^(n+1)/(n+1) : ℝ):ℂ) * ∫ d : Fin n → OSFourSpace,
    wilsonReturnWeight L T d * (Complex.I*(circulation A d:ℂ))^k *
      Complex.exp ((t:ℂ)*(Complex.I*(circulation A d:ℂ))) ∂law L T n

/-- Differentiate the infinite hopping series itself. This suffices for the
real Taylor coefficients and their multilinear polarization at zero field. -/
theorem traceJet_derivative {L lam : ℝ} (hL : 0<L) (hlam : 0≤lam) (hsmall : 2*lam<1)
    (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι) (A : WilsonContinuousConnection)
    (ha : ∀ x, ‖A x‖≤1) (k : ℕ) (t : ℝ) :
    HasDerivAt (traceJet L lam T A k) (traceJet L lam T A (k+1) t) t := by
  let Z := fun n (d : Fin n → OSFourSpace) => Complex.I*(circulation A d:ℂ)
  let F := fun (a n : ℕ) (r : ℝ) (d : Fin n → OSFourSpace) =>
    wilsonReturnWeight L T d * (Z n d)^a * Complex.exp ((r:ℂ)*Z n d)
  let B := fun (a n : ℕ) (d : Fin n → OSFourSpace) => ‖wilsonReturnWeight L T d‖ * wilsonReturnPerimeter d^a
  let c := fun n : ℕ => lam^(n+1)/(n+1)
  have cont (a n) (r : ℝ) : Continuous (F a n r) := by
    have hZ : Continuous (Z n) := continuous_const.mul (Complex.continuous_ofReal.comp (circulation_cont A))
    exact ((wilson_return_weight_continuous hL T).mul (hZ.pow _)).mul
      (Complex.continuous_exp.comp (continuous_const.mul hZ))
  have cap (a n) (r : ℝ) (d) : ‖F a n r d‖ ≤ B a n d := by
    have h : ‖Complex.exp ((r:ℂ)*Z n d)‖ = 1 := by simp [Z,Complex.norm_exp,Complex.mul_re]
    simp only [F,norm_mul,h,mul_one,norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [Z] using circulation_bound A ha d
  obtain ⟨C,hC,H⟩ := wilson_continuous_density_bounded hL T
  have iB (a n) : Integrable (B a n) (law L T n) := (wilson_return_moment_integral hL T hC H a n).1
  have iF (a n r) : Integrable (F a n r) (law L T n) := (iB a n).mono' (cont a n r).aestronglyMeasurable
    (.of_forall (cap a n r))
  have cn (n) : 0 ≤ c n := div_nonneg (pow_nonneg hlam _) (by positivity)
  have bound (a n r) : ‖(c n:ℂ)*(∫ d,F a n r d ∂law L T n)‖ ≤
      lam^(n+1)*(∫ d,B a n d ∂law L T n) := by
    rw [norm_mul,Complex.norm_real, Real.norm_of_nonneg (cn _)]
    apply mul_le_mul _ ((norm_integral_le_integral_norm _).trans
      (integral_mono (iF _ _ _).norm (iB _ _) (cap _ _ _))) (norm_nonneg _)
      (pow_nonneg hlam _)
    exact div_le_self (pow_nonneg hlam _) (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)
  have diff (n : ℕ) (r : ℝ) : HasDerivAt (fun r : ℝ => (c n:ℂ)*∫ d,F k n r d ∂law L T n)
      ((c n:ℂ)*∫ d,F (k+1) n r d ∂law L T n) r := by
    apply HasDerivAt.const_mul
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun r => F k n r)
      (F':=fun r => F (k+1) n r) (bound:= B (k+1) n) (x₀:=r) (μ:=law L T n)
      (by norm_num : (0:ℝ)<1) (.of_forall fun x => (cont _ _ x).aestronglyMeasurable)
      (iF _ _ _) (cont _ _ r).aestronglyMeasurable (.of_forall fun d x _ => cap _ _ x d) (iB _ _) ?_).2
    apply ae_of_all
    intro d x _
    convert (((((hasDerivAt_id (x:ℂ)).mul_const (Z n d)).cexp).const_mul
      (wilsonReturnWeight L T d*(Z n d)^k)).comp_ofReal) using 1
    simp only [id_eq,one_mul,F,pow_succ]
    ring
  apply hasDerivAt_tsum (wilson_return_all_lengths hL hlam hsmall T (k+1)) diff (bound (k+1))
    (Summable.of_norm_bounded (wilson_return_all_lengths hL hlam hsmall T k) (fun n => bound k n 0)) t


theorem traceJet_zero_eq_links (L lam : ℝ) (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι)
    (A : WilsonContinuousConnection) (t : ℝ) :
    traceJet L lam T A 0 t = ∑' n : ℕ, ((lam^(n+1)/(n+1) : ℝ):ℂ) *
      ∫ d : Fin n → OSFourSpace, wilsonReturnWeight L T d * ∏ j,
        wilsonLinkPhase (t • A : WilsonContinuousConnection)
          (wilsonFiniteStart (wilsonReturnSteps d) j) (wilsonReturnSteps d j) ∂law L T n := by
  apply tsum_congr
  intro n
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro d
  simp only [pow_zero,mul_one]
  congr 1
  simp only [wilsonLinkPhase,←Complex.exp_sum]
  congr 1
  have hl (x z : OSFourSpace) : wilsonLineIntegral (t • A : WilsonContinuousConnection) x z =
      t*wilsonLineIntegral A x z := by
    simp [wilsonLineIntegral,intervalIntegral.integral_const_mul]
  simp only [hl,Complex.ofReal_mul,circulation,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem traceJet_all_orders {L lam : ℝ} (hL : 0<L) (hlam : 0≤lam) (hsmall : 2*lam<1)
    (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι) (A : WilsonContinuousConnection)
    (ha : ∀ x, ‖A x‖≤1) (k : ℕ) :
    iteratedDeriv k (traceJet L lam T A 0) = traceJet L lam T A k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun t => (traceJet_derivative hL hlam hsmall T A ha k t).deriv

end UV.WilsonRelative
