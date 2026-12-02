import UV.AnalyticShellResolvent
import UV.StableRotatedBranch
import UV.LocalNumeratorJump

/-! Actual regulated stable-half PV/delta jumps on regular massive shell
charts, using a derived common C1 bound for the regulated numerators. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace UV

theorem localPrincipalValue_congr {R : ℝ} (hR : 0 < R) {f g : ℝ → ℂ}
    (he : ∀ x ∈ Icc (-R) R, f x = g x) :
    localPrincipalValue R f = localPrincipalValue R g := by
  have h0 : (0 : ℝ) ∈ Icc (-R) R := by constructor <;> linarith
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  unfold localPrincipalValue
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hz] with x hx hxI
  rw [uIoc_of_le (by linarith : -R ≤ R)] at hxI
  rw [dslope_of_ne _ hx, dslope_of_ne _ hx, slope_def_module, slope_def_module,
    he 0 h0, he x ⟨hxI.1.le, hxI.2⟩]

theorem localPrincipalValue_const_mul (R : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    localPrincipalValue R (fun x => c * f x) = c * localPrincipalValue R f := by
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  unfold localPrincipalValue
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hz] with x hx _hxI
  simp only [dslope_of_ne _ hx, slope_def_module, sub_zero, Complex.real_smul]
  ring

def stableLocalRegulatedPair (R a c η ε : ℝ) (ψ : ℝ → ℂ) : ℂ :=
  localResolventPair R η ε (fun x =>
    exp (-(a : ℂ) * principalSqrt (-shellComplexPoint c η ε x)) * ψ x)

/-- Here s=c+x>0, hence theta(s)=1; the shell delta weight is cos(a sqrt(c)). -/
theorem stable_local_coefficient_jump (a : ℝ) {c : ℝ} (hc : 0 < c)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    Tendsto (fun ε : ℝ => stableLocalRegulatedPair (c / 4) a c 1 ε ψ -
      stableLocalRegulatedPair (c / 4) a c (-1) ε ψ) (𝓝[>] 0)
      (𝓝 ((2 * I) * localPrincipalValue (c / 4)
        (fun x => (Real.sin (a * Real.sqrt (c + x)) : ℂ) * ψ x) -
          (2 * Real.pi * I * (Real.cos (a * Real.sqrt c) : ℂ)) * ψ 0)) := by
  let φ := fun η x : ℝ => stableRotatedNumerator a η (shellComplexPoint c η 0 x) * ψ x
  have hR : 0 < c / 4 := by positivity
  have h0 : (0 : ℝ) ∈ Icc (-(c / 4)) (c / 4) := by constructor <;> linarith
  have hφd (η x : ℝ) (hx : x ∈ Icc (-(c / 4)) (c / 4)) : DifferentiableAt ℝ (φ η) x :=
    (analytic_shell_point_hasDerivAt (stableRotatedNumerator_analytic a η) hc η 0 hx).differentiableAt.mul
      (hψ.differentiable_one x)
  have hφc (η : ℝ) : ContinuousOn (φ η) (Icc (-(c / 4)) (c / 4)) :=
    fun x hx => (hφd η x hx).continuousAt.continuousWithinAt
  have hphase (η : ℝ) (hη : η ^ 2 = 1) (x : ℝ) (hx : x ∈ Icc (-(c / 4)) (c / 4)) :
      φ η x = ((Real.cos (a * Real.sqrt (c + x)) : ℂ) +
        I * (η * Real.sin (a * Real.sqrt (c + x)) : ℝ)) * ψ x := by
    dsimp only [φ]
    rw [shellComplexPoint_zero, stableRotatedNumerator_real_phase a hη (by linarith [hx.1])]
  have hb (η : ℝ) (hη : η ^ 2 = 1) :
      Tendsto (fun ε : ℝ => localResolventPair (c / 4) η ε
        (fun x => stableRotatedNumerator a η (shellComplexPoint c η ε x) * ψ x)) (𝓝[>] 0)
        (𝓝 (localPrincipalValue (c / 4) (φ η) - (I * (η * Real.pi : ℝ)) * φ η 0)) := by
    have h := analytic_shell_resolvent_boundary (stableRotatedNumerator_analytic a η) hc hη hψ
    simpa only [φ, shellComplexPoint_zero, add_zero] using h
  have ht := (hb 1 (by norm_num)).sub (hb (-1) (by norm_num))
  have hdiff : localPrincipalValue (c / 4) (fun x => φ 1 x - φ (-1) x) =
      (2 * I) * localPrincipalValue (c / 4)
        (fun x => (Real.sin (a * Real.sqrt (c + x)) : ℂ) * ψ x) := by
    calc
      _ = localPrincipalValue (c / 4) (fun x => (2 * I) *
          ((Real.sin (a * Real.sqrt (c + x)) : ℂ) * ψ x)) := by
        apply localPrincipalValue_congr hR
        intro x hx
        rw [hphase 1 (by norm_num) x hx, hphase (-1) (by norm_num) x hx]
        push_cast
        ring
      _ = _ := localPrincipalValue_const_mul _ _ _
  have hsum : φ 1 0 + φ (-1) 0 = (2 * (Real.cos (a * Real.sqrt c) : ℂ)) * ψ 0 := by
    rw [hphase 1 (by norm_num) 0 h0, hphase (-1) (by norm_num) 0 h0]
    simp only [add_zero]
    push_cast
    ring
  have hlim : (localPrincipalValue (c / 4) (φ 1) - (I * ((1 : ℝ) * Real.pi : ℝ)) * φ 1 0) -
      (localPrincipalValue (c / 4) (φ (-1)) - (I * ((-1 : ℝ) * Real.pi : ℝ)) * φ (-1) 0) =
      (2 * I) * localPrincipalValue (c / 4)
        (fun x => (Real.sin (a * Real.sqrt (c + x)) : ℂ) * ψ x) -
          (2 * Real.pi * I * (Real.cos (a * Real.sqrt c) : ℂ)) * ψ 0 := by
    calc
      _ = localPrincipalValue (c / 4) (fun x => φ 1 x - φ (-1) x) -
          I * Real.pi * (φ 1 0 + φ (-1) 0) := by
        rw [localPrincipalValue_sub hR (hφc 1) (hφd 1 0 h0) (hφc (-1)) (hφd (-1) 0 h0)]
        push_cast
        ring
      _ = _ := by rw [hdiff, hsum]; ring
  rw [hlim] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he (η : ℝ) (hη : η ^ 2 = 1) :
      stableLocalRegulatedPair (c / 4) a c η ε ψ = localResolventPair (c / 4) η ε
        (fun x => stableRotatedNumerator a η (shellComplexPoint c η ε x) * ψ x) := by
    unfold stableLocalRegulatedPair
    congr 1
    funext x
    unfold shellComplexPoint
    rw [stable_regulated_numerator_rotated a (c + x) hη hε]
  rw [he 1 (by norm_num), he (-1) (by norm_num)]

theorem stable_massive_local_coefficient_jump (a : ℝ) {m : ℝ} (hm : 0 < m)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    Tendsto (fun ε : ℝ => stableLocalRegulatedPair (m ^ 2 / 4) a (m ^ 2) 1 ε ψ -
      stableLocalRegulatedPair (m ^ 2 / 4) a (m ^ 2) (-1) ε ψ) (𝓝[>] 0)
      (𝓝 ((2 * I) * localPrincipalValue (m ^ 2 / 4)
        (fun x => (Real.sin (a * Real.sqrt (m ^ 2 + x)) : ℂ) * ψ x) -
          (2 * Real.pi * I * (Real.cos (a * m) : ℂ)) * ψ 0)) := by
  simpa only [Real.sqrt_sq hm.le] using stable_local_coefficient_jump a (sq_pos_of_pos hm) hψ

theorem stable_massive_local_directed_jump (a : ℝ) {m : ℝ} (hm : 0 < m)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    Tendsto (fun ε : ℝ =>
      Carrier.directedEmbedding (stableLocalRegulatedPair (m ^ 2 / 4) a (m ^ 2) 1 ε ψ) -
      Carrier.directedEmbedding (stableLocalRegulatedPair (m ^ 2 / 4) a (m ^ 2) (-1) ε ψ)) (𝓝[>] 0)
      (𝓝 (Carrier.directedEmbedding ((2 * I) * localPrincipalValue (m ^ 2 / 4)
        (fun x => (Real.sin (a * Real.sqrt (m ^ 2 + x)) : ℂ) * ψ x) -
          (2 * Real.pi * I * (Real.cos (a * m) : ℂ)) * ψ 0))) := by
  have h := (directedEmbedding_continuous.tendsto _).comp (stable_massive_local_coefficient_jump a hm hψ)
  simpa only [Function.comp_def, map_sub] using h

end UV
