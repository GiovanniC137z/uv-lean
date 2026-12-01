import UV.NeutralTipPreparedCharge

/-! Normalization of the first hopping derivative of the charge response.
The zero-hop numerator vanishes, so differentiation of the denominator
makes no contribution. The electric-independent positive vacuum value
rescales all nine nonconstant regular terms and the logarithmic singularity. -/

noncomputable section
namespace UV.SeamResummed
open MeasureTheory Filter Set Real UV.NeutralTipMaxwell UV.NeutralTipCharge UV.OpticalPairVolume
open scoped Topology

/-- The degree-eighteen polynomial and the two twentieth-order remainder
limits for the derivative in hopping at zero. The polynomial uses moments
of the same path cost as the Laplace transform. -/
def FirstHoppingChargeExpansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℝ) (N D : ℝ → ℝ → ℝ) (scale K : ℝ) : Prop :=
  let F := fun e : ℝ => deriv (fun g => N e g / D e g) 0
  let P := fun e : ℝ => scale * chargeMomentPolynomial μ A (e^2)
  (∀ e, F e = scale * (∫ x, exp (-(e^2*A x)) ∂μ)) ∧
    Tendsto (fun e : ℝ => (F e-P e)/e^20) (𝓝[>] 0) atTop ∧
    Tendsto (fun e : ℝ => (F e-P e)/(e^20 * log (1/e^2))) (𝓝[>] 0) (𝓝 (scale*K))

theorem normalized_first_hopping_obstruction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (N D : ℝ → ℝ → ℝ) {c d₀ K : ℝ}
    (hc : 0 < c) (hd₀ : 0 < d₀) (n₀ : ∀ e, N e 0 = 0) (den₀ : ∀ e, D e 0 = d₀)
    (n₁ : ∀ e, HasDerivAt (N e) (c * ∫ x, exp (-(e^2*A x)) ∂μ) 0)
    (den₁ : ∀ e, DifferentiableAt ℝ (D e) 0)
    (loglim : Tendsto (fun u : ℝ => ((∫ x,exp (-(u*A x)) ∂μ)-chargeMomentPolynomial μ A u) /
      (u^10*log (1/u))) (𝓝[>] 0) (𝓝 K))
    (grow : Tendsto (fun e : ℝ => ((∫ x,exp (-(e^2*A x)) ∂μ)-chargeMomentPolynomial μ A (e^2)) /
      e^20) (𝓝[>] 0) atTop) : FirstHoppingChargeExpansion μ A N D (c/d₀) K := by
  let F := fun e : ℝ => deriv (fun g => N e g / D e g) 0
  let L := fun u : ℝ => ∫ x, exp (-(u*A x)) ∂μ
  have slope (e : ℝ) : F e = (c/d₀)*L (e^2) := by
    have hnz : D e 0 ≠ 0 := (den₀ e).trans_ne hd₀.ne'
    have Q := ((n₁ e).div (den₁ e).hasDerivAt hnz).deriv
    change F e = _ at Q
    rw [Q, n₀ e, den₀ e]
    dsimp only [L]
    field_simp
    simp
  have ren (e : ℝ) : F e - (c/d₀) * chargeMomentPolynomial μ A (e^2) =
      (c/d₀) * (L (e^2) - chargeMomentPolynomial μ A (e^2)) := by
    rw [slope, mul_sub]
  have esq : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with e he using sq_pos_of_pos (mem_Ioi.mp he)
  refine ⟨slope, ?_, ?_⟩
  · apply (grow.const_mul_atTop (div_pos hc hd₀)).congr
    intro e
    change _ = (F e-_)/_
    rw [ren, mul_div_assoc]
  · apply ((loglim.comp esq).const_mul (c/d₀)).congr
    intro e
    change _ = (F e-_)/_
    rw [ren, mul_div_assoc]
    simp only [Function.comp_apply, ← pow_mul, L]

/-- Apply the quotient rule and charge asymptotics to the physical Coulomb
and transverse path cost. The inputs on the correlators are precisely their
zero-hop values and first hopping derivatives. -/
theorem physical_first_hopping_obstruction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d κ T : ℝ} (hd : 0<d) (hk : 0<κ) (hT : 0≤T)
    {ρ : ℝ→ℝ} (hρ : Measurable ρ) (nn : ∀ r,0<r → 0≤ρ r) [IsProbabilityMeasure (quarticRadiusLaw ρ)]
    {B ρ₀ : ℝ} (hB : 0≤B) (h0 : 0<ρ₀) (bound : ∀ r,0<r → |ρ r|≤B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (hop : Ω→ℝ×HeatStepSpace) (mh : Measurable hop) (law : μ.map hop=(quarticRadiusLaw ρ).prod (heatStepLaw κ))
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] (radial : Ω→RadialHistory T) (mr : Measurable radial)
    (rad : μ.map radial=neutralRadialLaw ν)
    (s : Ω→ℝ) (ms : Measurable s)
    (N D : ℝ → ℝ → ℝ) {c d₀ : ℝ} (hc : 0 < c) (hd₀ : 0 < d₀)
    (n₀ : ∀ e, N e 0 = 0) (den₀ : ∀ e, D e 0 = d₀) (den₁ : ∀ e, DifferentiableAt ℝ (D e) 0) :
    let V := (2*π/d)^3
    let z := fun x => sqrt (hop x).1 • (hop x).2
    let A := fun x => cubicChord d (hop x)+coulombAfter (fun _ => d) V (s x) (radial x) (fun _ => z x)
    (∀ e, HasDerivAt (N e) (c * ∫ x, exp (-(e^2*A x)) ∂μ) 0) →
      FirstHoppingChargeExpansion μ A N D (c/d₀) (chordConstant κ ρ₀/(Nat.factorial 9:ℝ)) := by
  intro V z A n₁
  have physical := physical_coulomb_twentieth_order μ hd hk hT hρ nn hB h0 bound tip hop mh law
    ν radial mr rad s ms
  exact normalized_first_hopping_obstruction μ A N D hc hd₀ n₀ den₀ n₁ den₁ physical.2.2.1 physical.2.2.2

end UV.SeamResummed
