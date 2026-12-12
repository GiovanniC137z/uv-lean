import UV.TipFinishOperator
import UV.TipWilsonCellGap

/-!
Neutral-tip charge logarithm in the cubic torus normalization.
The three readouts are the instantaneous hopping form, the positive
one-hop slab integral, and the reduced one-pair resolvent in the
photon vacuum and constant spatial waves. No transfer hypothesis or
time-uniform Coulomb moment assumption enters the final identities.
-/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open UV.OpticalCurrentCone UV.SeamResummed.DurationSample
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ComplexInnerProductSpace ENNReal Topology

/-- The shifted pair resolvent is exactly the positive one-hop
half-line response.  This equality precedes the charge expansion. -/
theorem neutral_pair_resolvent_readout {d κ m : ℝ} (hm : 0 < m) (hk : 0 < κ)
    (b : CellBasis) (hc : CubicReadout b d) (e : ℝ) :
    neutralPairResolventEntry b κ m e =
      (stationaryHopIntegral (sampleLaw hk) m (DurationSample.cost d) (e^2) : ℂ) :=
  (neutral_pair_resolvent_exchange hm hk b e
    (fun z => (neutral_cell_inverse_gap b z e m).2)).trans
    (stationary_fibre_response hm hk b hc e (prefix_pair_readout hk b e))

/-- The degree-nine jet and the logarithmic remainder in the original
positive variable u = e², including division by the nonzero hopping. -/
theorem neutral_instantaneous_squared_log {d κ g : ℝ} (hd : 0 < d) (hk : 0 < κ) (hg : g ≠ 0) :
    let μ := (quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ)
    let A := cubicChord d
    let I := fun u => instantaneousHoppingForm (fun _ => d) ((2*π/d)^3)
      κ (sqrt u) g (fun r => (neutralProfile r:ℂ))/g
    (∀ k : ℕ, k ≤ 9 → iteratedDerivWithin k I (Ici 0) 0 =
      (-1:ℝ)^k * ∫ x,A x^k ∂μ) ∧
    Tendsto (fun u : ℝ => (I u-chargeMomentPolynomial μ A u)/(u^10*log (1/u)))
      (𝓝[>] 0) (𝓝 (chordConstant κ (neutralTipValue^2)/(Nat.factorial 9:ℝ))) := by
  intro μ A I
  obtain ⟨hμ,mρ,nn,⟨B,hB,bd⟩,tip⟩ := neutral_density_data
  letI := hμ
  letI : IsProbabilityMeasure (quarticRadiusLaw (physicalTipDensity fun r => (neutralProfile r:ℂ))) := hμ
  letI := heat_step_probability hk
  have ma : Measurable A := heat_chord_measurable hd (by positivity)
  obtain ⟨_,_,hn,_,_,_⟩ := heat_chord_bounds hd
  have pos (y) : 0 ≤ A y := hn y.1 y.2
  have tail := cubic_chord_tail hd hk mρ (fun r _ => nn r) hB bd tip
  let L := fun u : ℝ => ∫ y,exp (-(u*A y)) ∂μ
  have eq : EqOn I L (Ici 0) := by
    intro u hu
    have read := instantaneous_form_laplace hd hk (fun r => (neutralProfile r:ℂ))
      (Complex.measurable_ofReal.comp neutral_profile_normalized.1) g (sqrt u)
    unfold I
    rw [read,mul_div_cancel_left₀ _ hg,sq_sqrt hu]
    rfl
  refine ⟨fun k h => (iteratedDerivWithin_congr eq Set.left_mem_Ici).trans
    (laplace_charge_jet μ ma pos tail k h),?_⟩
  apply (charge_log_coefficient μ ma pos tail).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [eq (show u ∈ Ici 0 from (show 0 < u from hu).le)]

/-- Degree-nine right Taylor jet and logarithmic coefficient for the
actual reduced radial one-pair resolvent, integrated over the lifted
spatial variable. -/
theorem neutral_reduced_resolvent_log {d κ m : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < κ)
    (b : CellBasis) (hc : CubicReadout b d) :
    let η := (stationaryDuration m).prod (sampleLaw hk)
    let A := DurationSample.cost d
    let F := fun u : ℝ => (neutralPairResolventEntry b κ m (sqrt u)).re
    let P := fun u => 1/(2*m) * chargeMomentPolynomial η A u
    (∀ k : ℕ, k ≤ 9 → iteratedDerivWithin k F (Ici 0) 0 =
      1/(2*m)*((-1:ℝ)^k * ∫ x,A x^k ∂η)) ∧
    Tendsto (fun u : ℝ => (F u-P u)/(u^10*log (1/u))) (𝓝[>] 0)
      (𝓝 (chordConstant κ (neutralTipValue^2)/(2*m*(Nat.factorial 9:ℝ)))) := by
  intro η A F P
  have eq : EqOn F (stationaryHopIntegral (sampleLaw hk) m A) (Ici 0) := by
    intro u hu
    unfold F
    rw [neutral_pair_resolvent_readout hm hk b hc,sq_sqrt hu]
    rfl
  obtain ⟨_,jet,lim,_⟩ := sample_charge_expansion hm hd hk
  refine ⟨fun k h => (iteratedDerivWithin_congr eq Set.left_mem_Ici).trans (jet k h),?_⟩
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [eq (show u ∈ Ici 0 from (show 0 < u from hu).le)]


/-- The coefficient polynomial uses the same moments as the nine right
derivatives. The constant term is included by the case k = 0. -/
def NeutralLogJet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (mass D : ℝ) (F : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, k ≤ 9 → iteratedDerivWithin k F (Ici 0) 0 =
      mass*((-1:ℝ)^k * ∫ x,A x^k ∂μ)) ∧
  Tendsto (fun u : ℝ => (F u - mass*chargeMomentPolynomial μ A u)/(u^10*log (1/u)))
    (𝓝[>] 0) (𝓝 (mass*(D/(Nat.factorial 9:ℝ))))

/-- The three readouts of the neutral-tip charge asymptotic, with a
single spatial cell realizing the stated cubic momenta. The last readout
uses the actual radial operator inverse on the one-pair fibres. -/
theorem seam_uv_tip_log {m d κ T g : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < κ)
    (hT : 0 < T) (hg : g ≠ 0) :
    let D := neutralTipValue^2 * (∫ y : HeatStepSpace, ‖y‖^10 ∂heatStepLaw κ) /
      (5*(16*π)^10)
    let I := fun u => instantaneousHoppingForm (fun _ => d) ((2*π/d)^3)
      κ (sqrt u) g (fun r => (neutralProfile r:ℂ))/g
    let K := Kernel.const ℝ ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ))
    0 < D ∧
    NeutralLogJet ((quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ))
      (cubicChord d) 1 D I ∧
    NeutralLogJet (neutralContinuousHopLaw m κ hT) (@timedPhysicalCost T d)
      (slabMass m T) D (positiveSlabHop d m K) ∧
    ∃ b : CellBasis, boxVolume b=(2*π/d)^3 ∧
      (∀ k,latticeMomentum (reciprocalCell b) k=orderedTorusMomentum (fun _ => d) k) ∧
      NeutralLogJet ((stationaryDuration m).prod (sampleLaw hk))
        (DurationSample.cost d) (1/(2*m)) D (fun u => (neutralPairResolventEntry b κ m (sqrt u)).re) := by
  intro D I K
  have deq : D = chordConstant κ (neutralTipValue^2) := by
    unfold D chordConstant
    rw [heat_step_expected_tenth hk]
  rw [deq]
  refine ⟨?_,?_,?_,?_⟩
  · have hp := actual_neutral_tip.1
    unfold chordConstant
    positivity
  · simpa only [NeutralLogJet,one_mul] using neutral_instantaneous_squared_log hd hk hg
  · obtain ⟨_,jet,lim,_⟩ := UV.SeamAngular.seam_cubic_neutral_slab_log hT hd hk hm
    exact ⟨jet,lim⟩
  · obtain ⟨b,vol,modes⟩ := cubic_cell_reciprocal hd
    have hc : CubicReadout b d := fun {_ s} _ p => cubic_cell_cost vol modes (s,p)
    obtain ⟨jet,lim⟩ := neutral_reduced_resolvent_log hm hd hk b hc
    refine ⟨b,vol,modes,jet,?_⟩
    rw [show 1/(2*m)*(chordConstant κ (neutralTipValue^2)/(Nat.factorial 9:ℝ)) =
        chordConstant κ (neutralTipValue^2)/(2*m*(Nat.factorial 9:ℝ)) by ring]
    exact lim

end UV.OpticalPairVolume
