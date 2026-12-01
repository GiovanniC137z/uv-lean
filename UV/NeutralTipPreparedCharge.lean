import UV.SeamResummedCubic
import UV.NeutralTipCoulombModes

/-! The twentieth-order obstruction on a marked path with the prepared
Wilson chord marginal and the same dominated Coulomb evolution. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Filter Set Real UV.NeutralTipMaxwell UV.NeutralTipCharge UV.OpticalPairVolume
open scoped Topology

theorem prepared_neutral_twentieth_order {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d κ T : ℝ} (hd : 0<d) (hk : 0<κ) (hT : 0≤T)
    {ρ : ℝ→ℝ} (hρ : Measurable ρ) (nn : ∀ r,0<r → 0≤ρ r) [IsProbabilityMeasure (quarticRadiusLaw ρ)]
    {B ρ₀ : ℝ} (hB : 0≤B) (h0 : 0<ρ₀) (bound : ∀ r,0<r → |ρ r|≤B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (hop : Ω→ℝ×HeatStepSpace) (mh : Measurable hop) (law : μ.map hop=(quarticRadiusLaw ρ).prod (heatStepLaw κ))
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] (radial : Ω→RadialHistory T) (mr : Measurable radial)
    (rad : μ.map radial=neutralRadialLaw ν) (G : Ω→ℝ) (mg : Measurable G) (ng : ∀ x,0≤G x)
    (C : ℝ) (cg : ∀ᵐ x ∂μ,G x ≤ coulombClock C (radial x)) :
    let A := fun x => cubicChord d (hop x)+G x
    (∀ e : ℝ, Integrable (fun x => exp (-(e^2*A x))) μ) ∧
    (∀ k : ℕ,k≤9 → iteratedDerivWithin k (fun u : ℝ => ∫ x,exp (-(u*A x)) ∂μ) (Ici 0) 0 =
      (-1:ℝ)^k*(∫ x,A x^k ∂μ)) ∧
    (Tendsto (fun u : ℝ => ((∫ x,exp (-(u*A x)) ∂μ)-chargeMomentPolynomial μ A u)/(u^10*log (1/u)))
      (𝓝[>] 0) (𝓝 (chordConstant κ ρ₀/(Nat.factorial 9:ℝ)))) ∧
    Tendsto (fun e : ℝ => ((∫ x,exp (-(e^2*A x)) ∂μ)-chargeMomentPolynomial μ A (e^2))/e^20) (𝓝[>] 0) atTop := by
  intro A
  have ma : Measurable (cubicChord d) := heat_chord_measurable hd (by positivity)
  obtain ⟨_,_,hc,_,_,_⟩ := heat_chord_bounds hd
  have mA : Measurable A := (ma.comp mh).add mg
  have nA (x) : 0≤A x := add_nonneg (hc _ _) (ng x)
  have tail := cubic_chord_tail hd hk hρ nn hB bound tip
  have cb (t : ℝ) : μ.real {x | t<cubicChord d (hop x)}=
      ((quarticRadiusLaw ρ).prod (heatStepLaw κ)).real {z | t<cubicChord d z} := by
    rw [←law,map_measureReal_apply mh (measurableSet_lt measurable_const ma)]
    rfl
  have small := (uniform_gauss_moments hT ν C 11 μ radial mr rad G mg (.of_forall ng) cg).1
  have order : Integrable (fun x => G x^(11:ℝ)) μ := by simpa using small
  have trueTail := tenth_tail_add_coulomb μ (cubicChord d ∘ hop) G ng (by norm_num : (10:ℝ)<11) order
    (by simpa only [Function.comp_apply,cb] using tail)
  refine ⟨fun e => ?_,fun k h => laplace_charge_jet μ mA nA trueTail k h,
    charge_log_coefficient μ mA nA trueTail,
    positive_tail_twentieth_order μ mA nA (by unfold chordConstant; positivity) trueTail⟩
  apply Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (sq_nonneg e) (nA x))
/-- The separation in the Coulomb square is the same lifted heat displacement
as in the transverse Maxwell chord. After pair creation it is fixed during
the onsite evolution. The hop and radial path may be correlated. -/
theorem physical_coulomb_twentieth_order {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d κ T : ℝ} (hd : 0<d) (hk : 0<κ) (hT : 0≤T)
    {ρ : ℝ→ℝ} (hρ : Measurable ρ) (nn : ∀ r,0<r → 0≤ρ r) [IsProbabilityMeasure (quarticRadiusLaw ρ)]
    {B ρ₀ : ℝ} (hB : 0≤B) (h0 : 0<ρ₀) (bound : ∀ r,0<r → |ρ r|≤B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (hop : Ω→ℝ×HeatStepSpace) (mh : Measurable hop) (law : μ.map hop=(quarticRadiusLaw ρ).prod (heatStepLaw κ))
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] (radial : Ω→RadialHistory T) (mr : Measurable radial)
    (rad : μ.map radial=neutralRadialLaw ν)
    (s : Ω→ℝ) (ms : Measurable s) :
    let V := (2*π/d)^3
    let z := fun x => sqrt (hop x).1 • (hop x).2
    let A := fun x => cubicChord d (hop x)+coulombAfter (fun _ => d) V (s x) (radial x) (fun _ => z x)
    (∀ e : ℝ, Integrable (fun x => exp (-(e^2*A x))) μ) ∧
    (∀ k : ℕ,k≤9 → iteratedDerivWithin k (fun u : ℝ => ∫ x,exp (-(u*A x)) ∂μ) (Ici 0) 0 =
      (-1:ℝ)^k*(∫ x,A x^k ∂μ)) ∧
    (Tendsto (fun u : ℝ => ((∫ x,exp (-(u*A x)) ∂μ)-chargeMomentPolynomial μ A u)/(u^10*log (1/u)))
      (𝓝[>] 0) (𝓝 (chordConstant κ ρ₀/(Nat.factorial 9:ℝ)))) ∧
    Tendsto (fun e : ℝ => ((∫ x,exp (-(e^2*A x)) ∂μ)-chargeMomentPolynomial μ A (e^2))/e^20) (𝓝[>] 0) atTop := by
  intro V z A
  have hV : 0<V := by dsimp [V]; positivity
  have mz : Measurable z := (Real.continuous_sqrt.measurable.comp (measurable_fst.comp mh)).smul (measurable_snd.comp mh)
  have cost x := coulomb_after_clock hT hd (fun _ : Fin 3 => le_rfl) hV (s x) (radial x) (fun _ => z x) measurable_const
  exact prepared_neutral_twentieth_order μ hd hk hT hρ nn hB h0 bound tip hop mh law ν radial mr rad _
    (measurable_coulomb_after hT (fun _ => d) s radial (fun p => z p.1) ms mr (mz.comp measurable_fst))
    (fun x => (cost x).1) _ (.of_forall fun x => (cost x).2)

end UV.SeamResummed
