import UV.NextElasticOptical
import UV.MeasuredFinishDispersion

noncomputable section
namespace UV.Elastic
open Real MeasureTheory Set MeasuredFinish
open scoped ComplexInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def energy (r s : ℝ) := √(s+r^2)

theorem optical_integrable {t₀ r : ℝ} (ht : 0<t₀) (hr : 0<r)
    {ρ : ℝ → ℝ} (hm : Measurable ρ) (hn : ∀ s ∈ Ioi t₀, 0≤ρ s)
    (hi : IntegrableOn (fun s => ρ s/s) (Ioi t₀)) (τ : ℝ) :
    IntegrableOn (fun s => ρ s/s*(exp (-(energy r s*|τ|))/(2*energy r s))) (Ioi t₀) := by
  apply (hi.div_const (2*r)).mono' (by unfold energy; exact (by fun_prop : Measurable _).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h := ht.trans hs
  have p := hn s hs
  have hw : r ≤ energy r s := le_sqrt_of_sq_le (by linarith)
  have hw' := hr.trans_le hw
  rw [norm_of_nonneg (by positivity),←mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity : 0≤ρ s/s)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0≤energy r s*|τ|)))) (by positivity : 0≤2*energy r s)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- In the Q=1 sector the quartet vanishes. F gives pair coordinates
on the pair summand, which propagates by its free energy. -/
theorem excitation_covariance (J : H →L[ℝ] H) (T : H →L[ℂ] H)
    (p f : H) (unit : ‖p‖=1) (orth : ⟪p,f⟫=0)
    {Z r t₀ : ℝ} (hZ : 0<Z) (hr : 0<r) (ht : 0<t₀) (τ e : ℝ)
    (symm : ∀ a b, ⟪a,T b⟫=⟪T a,b⟫) (free : T p = exp (-(r*|τ|)) • p)
    (hp : let q := (e*√(2*r)) • f; J p = (angle Z ‖q‖ / ‖q‖) • q)
    (hq : let q := (e*√(2*r)) • f; J q = (-(angle Z ‖q‖ * ‖q‖)) • p)
    (F : H → ℝ → V) (u : ℝ → V) (ρ : ℝ → ℝ)
    (coord : ∀ a b, ⟪p,a⟫=0 → ⟪p,b⟫=0 →
      ⟪a,b⟫ = ∫ s in Ioi t₀, ⟪F a s,F b s⟫)
    (row : ∀ s ∈ Ioi t₀, F f s = (√(2*energy r s*s))⁻¹ • u s)
    (mass : ∀ s ∈ Ioi t₀, ‖u s‖^2 = ρ s)
    (propagate : ∀ s ∈ Ioi t₀, F (T f) s = exp (-(energy r s*|τ|)) • F f s) :
    let q := (e*√(2*r)) • f
    let x := √((Z+‖q‖^2)/(2*r)) • p
    let U := NormedSpace.exp ℝ J
    ⟪U x,T (U x)⟫ = Complex.ofReal (Z/(2*r)*exp (-(r*|τ|)) +
      e^2*∫ s in Ioi t₀, ρ s/s*(exp (-(energy r s*|τ|))/(2*energy r s))) := by
  have htf : ⟪p,T f⟫=0 := by rw [symm,free,←Complex.coe_smul,inner_smul_left,orth,mul_zero]
  have ef : ⟪f,T f⟫ = (↑(∫ s in Ioi t₀, ρ s/s*(exp (-(energy r s*|τ|))/(2*energy r s))) : ℂ) := by
    rw [coord f _ orth htf,←integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have ps := ht.trans hs
    have hw : 0<energy r s := by unfold energy; positivity
    dsimp only
    rw [propagate s hs,←Complex.coe_smul,inner_smul_right,inner_self_eq_norm_sq_to_K,row s hs,
      norm_smul,Real.norm_eq_abs]
    norm_cast
    rw [mul_pow,sq_abs,inv_pow,sq_sqrt (by positivity),mass s hs]
    change Complex.ofReal (exp (-(energy r s*|τ|))) * Complex.ofReal ((2*energy r s*s)⁻¹*ρ s) = _
    rw [←Complex.ofReal_mul,Complex.ofReal_inj]
    ring
  dsimp only
  rw [optical J T p f unit orth hZ hr |τ| e symm free hp hq,ef]
  push_cast
  ring

theorem contact_terms {ρ : ℝ→ℝ} {t₀ X : ℝ} (ht : 0<t₀)
    (hm : Measurable ρ) (hn : ∀ s ∈ Ioi t₀, 0≤ρ s)
    (hi : IntegrableOn (fun s => ρ s/s) (Ioi t₀)) (hM : IntegrableOn ρ (Ioi t₀))
    (hX : 0<X) (e : ℝ) :
    let R := ∫ s in Ioi t₀, ρ s/(X+s)
    let Z := 1-e^2 * ∫ s in Ioi t₀, ρ s/s
    let D := Z/X + e^2*(∫ s in Ioi t₀, ρ s/(s*(X+s)))
    X*D = 1-e^2*R ∧ X^2*D = X-e^2*(∫ s in Ioi t₀, ρ s) +
      e^2*(∫ s in Ioi t₀, s*ρ s/(X+s)) := by
  intro R Z D
  obtain ⟨hR,_,h⟩ := inverse_spectrum_density ht hm hn hi hX e
  have hx : X*D=1-e^2*R := by unfold D Z R; rw [←h]; field_simp
  have hs : (∫ s in Ioi t₀, s*ρ s/(X+s)) = (∫ s in Ioi t₀, ρ s) - X*R := by
    unfold R
    rw [← integral_const_mul,← integral_sub hM (hR.const_mul X)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hst
    have := ht.trans hst
    dsimp only
    field_simp
    ring
  exact ⟨hx,by rw [hs,pow_two,mul_assoc,hx]; ring⟩
end UV.Elastic
