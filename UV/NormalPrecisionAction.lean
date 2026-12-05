import UV.CompletionRootMagneticDifferentialCore
import UV.ContinueWilsonTorusBasis
import UV.ContinueWilsonVisitChargedTrace

/-! The local mixed-derivative action for a transverse Fourier mode and
its normal precision multiplier. Each selected normal coordinate acts
through an actual derivative of a normal Schwartz field. -/
noncomputable section
namespace UV.NormalPrecision
open MeasureTheory
open scoped SchwartzMap InnerProductSpace
open UV.RootMagneticPhysicalFourier UV.RootMagneticDifferentialCore

abbrev Normal (d : ℕ) := EuclideanSpace ℝ (Fin d)

def mixedDerivative {d : ℕ} : List (Fin d) → 𝓢(Normal d,ℂ) → 𝓢(Normal d,ℂ)
  | [], f => f
  | j::axes, f => SchwartzMap.pderivCLM ℂ (EuclideanSpace.single j 1) (mixedDerivative axes f)

/-- The sign and factor i are those of the physical angular Fourier
transform on the normal variables. -/
theorem mixed_derivative_symbol {d : ℕ} (axes : List (Fin d)) (f : 𝓢(Normal d,ℂ)) (ξ : Normal d) :
    physicalFourierIntegral (mixedDerivative axes f) ξ =
      (axes.map (fun j => Complex.I * (ξ j : ℂ))).prod * physicalFourierIntegral f ξ := by
  induction axes with
  | nil => simp [mixedDerivative]
  | cons j axes ih =>
    simp only [mixedDerivative, physicalFourier_pderiv, ih, List.map_cons, List.prod_cons,
      EuclideanSpace.inner_single_right]
    simp [mul_assoc]

/-- A fixed tangential Fourier mode of squared momentum z. Each factor of
the positive tangential Laplacian contributes z. -/
def localModeTerm {d : ℕ} (z : ℝ) (S : Finset (Fin d)) (f : 𝓢(Normal d,ℂ)) : 𝓢(Normal d,ℂ) :=
  ((z^(d-S.card):ℝ):ℂ) • mixedDerivative S.toList f

private theorem fourier_smul {d : ℕ} (c : ℂ) (f : 𝓢(Normal d,ℂ)) (ξ : Normal d) :
    physicalFourierIntegral (c • f) ξ = c * physicalFourierIntegral f ξ := by
  unfold physicalFourierIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp [mul_left_comm]

theorem local_term_spectral_square {d : ℕ} (z : ℝ) (S : Finset (Fin d)) (f : 𝓢(Normal d,ℂ))
    (ξ : Normal d) :
    ‖physicalFourierIntegral (localModeTerm z S f) ξ‖^2 =
      (∏ j ∈ S, (ξ j)^2) * (z^2)^(d-S.card) * ‖physicalFourierIntegral f ξ‖^2 := by
  rw [localModeTerm, fourier_smul, mixed_derivative_symbol,
    ← List.prod_toFinset _ S.nodup_toList, Finset.toList_toFinset]
  simp only [norm_mul, norm_prod, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, ← pow_mul]
  rw [← Finset.prod_pow S 2 (fun j => |ξ j|)]
  simp only [sq_abs]
  ring

/-- Plancherel in the normal variables and the exact powerset expansion.
For three axes the formula has precisely the eight derivatives in the
manuscript and an overall factor of one half. -/
theorem normal_mode_quadratic_action {d : ℕ} (z : ℝ) (f : 𝓢(Normal d,ℂ)) :
    (1/2:ℝ) * ∑ S : Finset (Fin d), ∫ r : Normal d, ‖localModeTerm z S f r‖^2 =
    (1/2:ℝ) * ∫ ξ : Normal d, (∏ j, (z^2+(ξ j)^2)) * ‖physicalFourierIntegral f ξ‖^2
      ∂physicalMomentumMeasure (Normal d) := by
  have hI (S : Finset (Fin d)) : Integrable
      (fun ξ => ‖physicalFourierIntegral (localModeTerm z S f) ξ‖^2) (physicalMomentumMeasure (Normal d)) := by
    have hmem := MemLp.ae_eq (physicalFourier_schwartz_ae (localModeTerm z S f))
      (Lp.memLp (physicalFourier ((localModeTerm z S f).toLp 2 volume)))
    exact hmem.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  congr 1
  simp_rw [← physicalFourier_schwartz_square_integral]
  rw [← integral_finset_sum _ (fun S _ => hI S)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ => ?_
  simp only [local_term_spectral_square, ← Finset.sum_mul]
  congr 1
  rw [show (∏ j, (z^2+(ξ j)^2)) = ∏ j, ((ξ j)^2 + z^2) from Finset.prod_congr rfl (fun j _ => add_comm _ _)]
  rw [Finset.prod_add]
  simp [Finset.card_sdiff_of_subset]

section Torus
open UV.ExtendCurvaturePotential (Torus normalizedTorusVolume torusCharacter torusCharacter_point_norm)
open UV.FurtherCurvatureShell (TorusMode)

def tangentialSquare (p : TorusMode) : ℝ := ∑ j, (p j : ℝ)^2

/-- The positive tangential Laplacian computed by actual chart translations
in the four coordinate directions of the fixed torus. -/
def tangentialLaplacian (u : Torus → ℂ) (x : Torus) : ℂ :=
  -∑ j, deriv (deriv (fun t => u (x + wilsonAxisDisplacement j t))) 0

theorem laplacian_character (p : TorusMode) (c : ℂ) :
    tangentialLaplacian (fun x => c * torusCharacter p x) =
      fun x => (tangentialSquare p : ℂ) * c * torusCharacter p x := by
  funext x
  have hj (j : Fin 4) : deriv (deriv (fun t => c * torusCharacter p (x + wilsonAxisDisplacement j t))) 0 =
      -(p j : ℂ)^2 * c * torusCharacter p x := by
    let k := ((p j : ℝ) : ℂ) * Complex.I
    let g (t : ℝ) := Complex.exp ((t : ℂ)*k)
    have hg (t : ℝ) : HasDerivAt g (g t * k) t := by
      simpa [g] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const k).cexp
    have he (t : ℝ) : c * torusCharacter p (x + wilsonAxisDisplacement j t) =
        (c * torusCharacter p x) * g t := by
      rw [wilson_torus_character_shift]
      dsimp [g,k]
      push_cast
      ring_nf
    rw [show (fun t => c * torusCharacter p (x + wilsonAxisDisplacement j t)) =
        fun t => (c * torusCharacter p x) * g t from funext he]
    rw [show deriv (fun t => (c * torusCharacter p x) * g t) =
        fun t => (c * torusCharacter p x) * (g t * k) from funext fun t => ((hg t).const_mul _).deriv]
    rw [(((hg 0).mul_const k).const_mul _).deriv]
    simp only [g,k,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,Complex.ofReal_intCast]
    linear_combination ((p j : ℂ)^2 * c * torusCharacter p x) * Complex.I_mul_I
  simp only [tangentialLaplacian, hj, tangentialSquare, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_intCast, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul]

theorem laplacian_power_character (n : ℕ) (p : TorusMode) (c : ℂ) :
    tangentialLaplacian^[n] (fun x => c * torusCharacter p x) =
      fun x => (tangentialSquare p : ℂ)^n * c * torusCharacter p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih, laplacian_character]
    simp [pow_succ',mul_assoc]

/-- The actual local differential action on a torus character, integrated
over its normalized Haar measure and physical normal coordinates. -/
theorem torus_normal_quadratic_action {d : ℕ} (p : TorusMode) (f : 𝓢(Normal d,ℂ)) :
    (1/2:ℝ) * ∑ S : Finset (Fin d), ∫ r : Normal d, ∫ x : Torus,
        ‖tangentialLaplacian^[d-S.card] (fun y =>
          mixedDerivative S.toList f r * torusCharacter p y) x‖^2 ∂normalizedTorusVolume =
      (1/2:ℝ) * ∫ ξ : Normal d, (∏ j, ((tangentialSquare p)^2 + (ξ j)^2)) *
        ‖physicalFourierIntegral f ξ‖^2 ∂physicalMomentumMeasure (Normal d) := by
  rw [← normal_mode_quadratic_action]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  simp [laplacian_power_character, torusCharacter_point_norm, localModeTerm]

open scoped ComplexConjugate

private theorem torus_parseval_finset (K : Finset TorusMode) (a : TorusMode → ℂ) :
    ∫ x, ‖∑ p ∈ K, a p * torusCharacter p x‖^2 ∂normalizedTorusVolume =
      ∑ p ∈ K, ‖a p‖^2 := by
  let u : C(Torus,ℂ) := ∑ p ∈ K, a p • torusCharacter p
  have hu (x : Torus) : u x = ∑ p ∈ K, a p * torusCharacter p x := by
    simp [u, ContinuousMap.sum_apply]
  have hto : ContinuousMap.toLp 2 normalizedTorusVolume ℂ u = ∑ p ∈ K, a p • wilsonFourierMode p := by
    simp [u, wilsonFourierMode]
  have hh := wilson_modes_orthonormal.inner_sum a a K
  rw [←hto, ContinuousMap.inner_toLp] at hh
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simpa only [hu, mul_comm, Complex.mul_conj, Complex.sq_norm] using hh


private theorem laplacian_character_sum (K : Finset TorusMode) (a : TorusMode → ℂ) :
    tangentialLaplacian (fun x => ∑ p ∈ K, a p * torusCharacter p x) =
      fun x => ∑ p ∈ K, (tangentialSquare p : ℂ) * a p * torusCharacter p x := by
  funext x
  have h (j : Fin 4) : deriv (deriv (fun t => ∑ p ∈ K, a p * torusCharacter p (x + wilsonAxisDisplacement j t))) 0 =
      ∑ p ∈ K, deriv (deriv (fun t => a p * torusCharacter p (x + wilsonAxisDisplacement j t))) 0 := by
    let C (p : TorusMode) (t : ℝ) := a p * torusCharacter p (x + wilsonAxisDisplacement j t)
    have hc (p : TorusMode) : ContDiff ℝ 2 (C p) := by
      unfold C
      simp_rw [wilson_torus_character_shift]
      have hcast : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
      push_cast
      fun_prop
    change deriv (deriv (fun t => ∑ p ∈ K, C p t)) 0 = _
    rw [show deriv (fun t => ∑ p ∈ K, C p t) = fun t => ∑ p ∈ K, deriv (C p) t from
      funext fun t => deriv_fun_sum (fun p _ => (hc p).differentiable (by norm_num) t)]
    exact deriv_fun_sum (fun p _ => ((hc p).deriv' (n := 1)).differentiable (by norm_num) 0)
  change -(∑ j, deriv (deriv (fun t => ∑ p ∈ K, a p * torusCharacter p (x + wilsonAxisDisplacement j t))) 0) = _
  simp_rw [h]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => congrFun (laplacian_character p (a p)) x

private theorem laplacian_power_sum (n : ℕ) (K : Finset TorusMode) (a : TorusMode → ℂ) :
    tangentialLaplacian^[n] (fun x => ∑ p ∈ K, a p * torusCharacter p x) =
      fun x => ∑ p ∈ K, (tangentialSquare p : ℂ)^n * a p * torusCharacter p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, laplacian_character_sum]
    simp [pow_succ', mul_assoc]

/-- The local form of a finite torus Fourier field, including every cross term
before integration. Haar orthogonality removes the cross terms. -/
theorem finite_torus_normal_quadratic_action {d : ℕ} (K : Finset TorusMode)
    (f : TorusMode → 𝓢(Normal d,ℂ)) :
    (1/2:ℝ) * ∑ S : Finset (Fin d), ∫ r : Normal d, ∫ x : Torus,
      ‖tangentialLaplacian^[d-S.card] (fun y => ∑ p ∈ K,
        mixedDerivative S.toList (f p) r * torusCharacter p y) x‖^2 ∂normalizedTorusVolume =
      ∑ p ∈ K, (1/2:ℝ) * ∫ ξ : Normal d, (∏ j, ((tangentialSquare p)^2 + (ξ j)^2)) *
        ‖physicalFourierIntegral (f p) ξ‖^2 ∂physicalMomentumMeasure (Normal d) := by
  have h (S : Finset (Fin d)) (r : Normal d) :
      ∫ x : Torus, ‖tangentialLaplacian^[d-S.card] (fun y => ∑ p ∈ K,
        mixedDerivative S.toList (f p) r * torusCharacter p y) x‖^2 ∂normalizedTorusVolume =
      ∑ p ∈ K, ‖localModeTerm (tangentialSquare p) S (f p) r‖^2 := by
    simp only [laplacian_power_sum]
    rw [torus_parseval_finset]
    simp [localModeTerm]
  simp_rw [h, ←normal_mode_quadratic_action]
  have hI (S : Finset (Fin d)) (p : TorusMode) :
      Integrable (fun r => ‖localModeTerm (tangentialSquare p) S (f p) r‖^2) := by
    exact ((localModeTerm (tangentialSquare p) S (f p)).memLp (2 : ENNReal) volume).integrable_norm_pow (by norm_num)
  simp_rw [integral_finset_sum K (fun p _ => hI _ p)]
  rw [Finset.sum_comm, Finset.mul_sum]

end Torus
end UV.NormalPrecision
