import UV.MovingGaussHilbert

/-! The actual two real Fourier Gauss tests per nonharmonic spatial momentum,
finite Coulomb form on each occupied position sector, and the integral
kernel of a charged hop and its Hilbert adjoint under the orbit phase. -/

noncomputable section
namespace UV.MovingGauss
open MeasureTheory Set Filter UV.SectorPlane
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal ComplexConjugate

/-- Real quadrature of a measured spatial gauge character. The complex
coefficient parametrizes its two real sine/cosine tests. -/
def measuredCharacter (a : ℝ) (p x : Spatial) : ℂ →ₗ[ℝ] ℝ where
  toFun z := Real.exp (-a*‖p‖)*(z * phase (-⟪p,x⟫_ℝ)).re
  map_add' z w := by simp [add_mul, mul_add]
  map_smul' s z := by simp [mul_assoc]; ring

theorem measured_generator {I : Type*} [Fintype I] (e a : ℝ) (p : Spatial)
    (s : I → ℝ) (x : I → Spatial) (z : ℂ) :
    configGenerator e (measuredCharacter a p) s x z =
      e * Real.exp (-a*‖p‖) * (z * chargeMode s x p).re := by
  simp only [configGenerator_apply,chargeMode, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change e * (s j * (Real.exp _ * (z*phase _).re)) = _
  rw [show z * ((s j : ℂ)*phase (-⟪p,x j⟫_ℝ)) = (s j:ℂ) * (z*phase (-⟪p,x j⟫_ℝ)) by ring]
  simp [Complex.mul_re]
  ring

/-- Acting by -i times the derivative in an arbitrary real quadrature yields
the actual smeared Fourier charge of the entire sector. -/
theorem constraint_character {I : Type*} [Fintype I] (e a : ℝ) (p : Spatial)
    (s : I → ℝ) (x : I → Spatial) (Ψ : ℂ → ℂ) (h : Gauss (configGenerator e (measuredCharacter a p) s x) Ψ)
    (χ z : ℂ) :
    -Complex.I * deriv (fun t : ℝ => Ψ (χ + t • z)) 0 =
      ((e * Real.exp (-a*‖p‖) * (z * chargeMode s x p).re:ℝ):ℂ) * Ψ χ := by
  rw [(h χ z).deriv, measured_generator]
  linear_combination -(((e * Real.exp (-a*‖p‖) * (z * chargeMode s x p).re:ℝ):ℂ)*Ψ χ) * Complex.I_mul_I

theorem coulomb_terms {δ : Fin 3 → ℝ} {d a : ℝ} (hd : 0<d)
    (hδ : ∀ i, d ≤ δ i) (ha : 0<a) :
    Summable (fun k : NonzeroMode => Real.exp (-(2*a*‖orderedTorusMomentum δ k.val‖))/‖orderedTorusMomentum δ k.val‖^2) := by
  let H (k : OrderedHopWinding) : ℝ := if k=0 then 0 else
    Real.exp (-(2*a*‖orderedTorusMomentum δ k‖))/‖orderedTorusMomentum δ k‖^2
  have hn (k) : 0 ≤ H k := by unfold H; split <;> positivity
  have hb := (ordered_torus_spatial_chord_budgets hd hδ ha).2
  have hh : (∑' k, ENNReal.ofReal (H k)) ≤
      ENNReal.ofReal (26/d^2)*ENNReal.ofReal ((2*a*d)⁻¹) := by
    convert hb using 1
    apply tsum_congr
    intro k
    by_cases h : k = 0 <;> simp [h,H]
  have hs := (UV.NeutralTipMaxwell.real_summable_of_envelope hn
    (show 0 ≤ (26/d^2)*((2*a*d)⁻¹) by positivity) (by rwa [ENNReal.ofReal_mul (by positivity)])).1
  exact hs.subtype (fun k => k≠0) |>.congr (fun k => by exact if_neg k.property)

/-- The full Coulomb form on every finite configuration is finite at positive
optical width. No bound on the number of charges is imposed. -/
theorem configuration_coulomb_summable {I : Type*} [Fintype I]
    {δ : Fin 3 → ℝ} {d a : ℝ} (hd : 0<d) (hδ : ∀ i, d ≤ δ i) (ha : 0<a)
    (e V : ℝ) (s : I → ℝ) (x : I → Spatial) :
    Summable (fun k : NonzeroMode => let p := orderedTorusMomentum δ k.val;
      e^2 * Real.exp (-(2*a*‖p‖)) * ‖chargeMode s x p‖^2 / ‖p‖^2 / (2*V)) := by
  let C := ∑ j, |s j|
  suffices H : Summable (fun k : NonzeroMode => let p := orderedTorusMomentum δ k.val;
      Real.exp (-(2*a*‖p‖))/‖p‖^2 * ‖chargeMode s x p‖^2) by
    exact ((H.mul_left (e^2)).div_const (2*V)).congr (fun k => by ring)
  apply ((coulomb_terms hd hδ ha).mul_right (C^2)).of_nonneg_of_le
  · intro k
    positivity
  · intro k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (chargeMode_norm_le s x _) 2) (by positivity)

/-- Dressing a two-sector kernel acts at the outgoing and the incoming
point. Taking its adjoint exchanges the phases and the sectors. -/
def dressedKernel {X Y : Type*} (outgoing : Y → ℝ) (incoming : X → ℝ)
    (K : Y → X → ℂ) (y : Y) (x : X) : ℂ := phase (outgoing y)*K y x*phase (-incoming x)

theorem dressed_adjoint_kernel {X Y : Type*} (b : Y → ℝ) (c : X → ℝ)
    (K : Y → X → ℂ) (y : Y) (x : X) :
    conj (dressedKernel b c K y x) = dressedKernel c b (fun x y => conj (K y x)) x y := by
  simp [dressedKernel,phase, ←Complex.exp_conj]
  ring

theorem hopping_intertwine {X Y : Type*} [MeasurableSpace X] (μ : Measure X)
    (b : Y → ℝ) (c : X → ℝ) (K : Y → X → ℂ) (f : X → ℂ) (y : Y) :
    ∫ x, dressedKernel b c K y x * (phase (c x)*f x) ∂μ =
      phase (b y) * ∫ x, K y x * f x ∂μ := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold dressedKernel
  calc
    _ = (phase (-c x)*phase (c x))*(phase (b y)*(K y x*f x)) := by ring
    _ = _ := by rw [phase_cancel,one_mul]

end UV.MovingGauss
