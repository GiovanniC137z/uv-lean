import UV.NeutralTipPreparedTilt

/-! The exact normalized neutral radial history in the cubic Maxwell logarithm.
The same lifted chord and history enter both electromagnetic costs. -/

noncomputable section
namespace UV.SeamAngular

open Real MeasureTheory Set Filter ProbabilityTheory
open UV.OpticalPairVolume UV.SeamResummed UV.NeutralTipCharge UV.NeutralTipPair
open UV.NeutralTipMaxwell UV.SectorPlane
open scoped ENNReal Topology

private theorem slab_marked_laws {T κ : ℝ} (hT : 0 < T) (hk : 0 < κ) :
    let K := Kernel.const ℝ ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ))
    (∀ s ∈ Ioc 0 T, (K s).map (fun x => timedHop (s,x)) =
      (quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ)) ∧
    (∀ s ∈ Ioc 0 T, (K s).map Prod.fst = neutralRadialLaw (neutralReferenceLaw hT)) := by
  intro K
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  constructor
  · intro s _
    have me : Measurable (fun r : RadialHistory T => r.val s) :=
      ((continuous_eval_const _).comp continuous_subtype_val).measurable
    change Measure.map (Prod.map (fun r : RadialHistory T => r.val s) id)
      ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ)) = _
    rw [← Measure.map_prod_map _ _ me measurable_id, Measure.map_id, neutral_continuous_radial_marginal hT]
  · intro s _
    change Measure.map Prod.fst ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ)) = _
    rw [Measure.map_fst_prod, measure_univ, one_smul, neutral_reference_retilt hT]

/-- On the positive-time continuous neutral law, the exact cubic torus
chord coefficient survives the full subsequent Coulomb evolution. -/
theorem seam_cubic_neutral_log {T d κ m : ℝ} (hT : 0 < T) (hd : 0 < d) (hk : 0 < κ) (hm : 0 < m) :
    let μ := neutralContinuousHopLaw m κ hT
    let A := @timedPhysicalCost T d
    let L := fun u : ℝ => ∫ p, exp (-(u * A p)) ∂μ
    (∀ e : ℝ, Integrable (fun p => exp (-(e^2 * A p))) μ) ∧
    (∀ n : ℕ, n ≤ 9 → iteratedDerivWithin n L (Ici 0) 0 = (-1:ℝ)^n * ∫ p, A p^n ∂μ) ∧
    Tendsto (fun u : ℝ => (L u - chargeMomentPolynomial μ A u) / (u^10 * log (1/u)))
      (𝓝[>] 0) (𝓝 (chordConstant κ (neutralTipValue^2) / (Nat.factorial 9:ℝ))) ∧
    Tendsto (fun e : ℝ => (L (e^2) - chargeMomentPolynomial μ A (e^2)) / e^20)
      (𝓝[>] 0) atTop := by
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := neutral_reference_probability hT
  letI := slab_time_probability hm hT
  obtain ⟨ip,mρ,nn,⟨B,hB,bd⟩,tip⟩ := neutral_density_data
  letI := ip
  obtain ⟨hop,rad⟩ := slab_marked_laws hT hk
  have hs := ae_slab_time hm hT
  exact marked_physical_charge hT.le hd hk (slabTimeLaw m T)
    (Kernel.const ℝ ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ)))
    mρ (fun r _ => nn r) hB (sq_pos_of_pos actual_neutral_tip.1) bd tip
    (neutralReferenceLaw hT) (hs.mono hop) (hs.mono rad)

/-- The unnormalized slab integral has the exact measured time factor.
Both the polynomial and the response use the same moving radial law. -/
theorem seam_cubic_neutral_slab_log {T d κ m : ℝ} (hT : 0 < T) (hd : 0 < d) (hk : 0 < κ) (hm : 0 < m) :
    let K := Kernel.const ℝ ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ))
    let μ := neutralContinuousHopLaw m κ hT
    let A := @timedPhysicalCost T d
    let P := fun u => slabMass m T * chargeMomentPolynomial μ A u
    (∀ u : ℝ, 0 ≤ u → positiveSlabHop d m K u = slabMass m T * ∫ x, exp (-(u*A x)) ∂μ) ∧
    (∀ k : ℕ, k ≤ 9 → iteratedDerivWithin k (positiveSlabHop d m K) (Ici 0) 0 =
      slabMass m T * ((-1:ℝ)^k * ∫ x, A x^k ∂μ)) ∧
    Tendsto (fun u : ℝ => (positiveSlabHop d m K u - P u)/(u^10*log (1/u))) (𝓝[>] 0)
      (𝓝 (slabMass m T * (chordConstant κ (neutralTipValue ^ 2)/(Nat.factorial 9:ℝ)))) ∧
    Tendsto (fun e : ℝ => (positiveSlabHop d m K (e^2) - P (e^2))/e^20) (𝓝[>] 0) atTop := by
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := neutral_reference_probability hT
  letI := slab_time_probability hm hT
  obtain ⟨ip,mρ,nn,⟨B,hB,bd⟩,tip⟩ := neutral_density_data
  letI := ip
  obtain ⟨hop,rad⟩ := slab_marked_laws hT hk
  exact time_averaged_one_hop_obstruction hT hd hk hm
    (Kernel.const ℝ ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ)))
    mρ (fun r _ => nn r) hB (sq_pos_of_pos actual_neutral_tip.1) bd tip
    (neutralReferenceLaw hT) hop rad

end UV.SeamAngular
