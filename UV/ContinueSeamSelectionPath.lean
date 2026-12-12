import UV.ContinueSeamSelectionClock

/-! The mixed one-hop electromagnetic cost on a common continuous radial
history and lifted heat sample. The stationary path law is the remaining
input to this transfer statement. -/

noncomputable section

namespace UV.SeamAngular

open Real MeasureTheory Set Filter UV.CollarEigenmode UV.MovingChargedDepth
open UV.OpticalPairVolume UV.SeamResummed UV.NeutralTipCharge UV.NeutralTipMaxwell UV.SectorPlane
open scoped ENNReal
open private after_cost_measurable after_cost_bounds from UV.NeutralTipLatticePath

/-- Mixed neutral/charged endpoint measure at the actual hop time. -/
def seamMixedHopMeasure {T : ℝ} (u : ℝ → ℝ) (μ : Measure (ℝ × NeutralHopSample T)) :
    Measure (ℝ × NeutralHopSample T) :=
  μ.withDensity (fun p => ENNReal.ofReal (seamMixedReadout u (timedHop p).1))

def seamPhysicalHopCost {T : ℝ} (A : ReciprocalCoordinates) (V : ℝ)
    (p : ℝ × NeutralHopSample T) : ℝ :=
  latticeHeatChord A V (timedHop p).1 (timedHop p).2 + latticeCostAfter A V p

theorem seam_physical_hop_cost_measurable {T : ℝ} (hT : 0 ≤ T) (A : ReciprocalCoordinates) (V : ℝ) :
    Measurable (@seamPhysicalHopCost T A V) :=
  ((lattice_heat_chord_measurable A V).comp measurable_timedHop).add (after_cost_measurable hT A V)

theorem seam_physical_hop_cost_nonneg {T : ℝ} (hT : 0 ≤ T) (A : ReciprocalCoordinates) {V : ℝ}
    (hV : 0 < V) (p : ℝ × NeutralHopSample T) : 0 ≤ seamPhysicalHopCost A V p := by
  obtain ⟨_, h⟩ := after_cost_bounds hT A hV
  exact add_nonneg (lattice_heat_chord_nonneg A hV _ _) (h p).1

/-- The full physical chord variance and evolving Coulomb energy have all
finite moments for a stationary charged path and its normalized heat mark.
The two costs may be correlated through both depth and displacement. -/
theorem seam_charged_hop_cost_moment {T : ℝ} (hT : 0 < T)
    (P : Measure (RadialHistory T)) [IsProbabilityMeasure P]
    (u : ℝ → ℝ) [IsProbabilityMeasure (radialLaw u)]
    (hstat : ∀ t ∈ Icc (0 : ℝ) T, P.map (fun r => r.val t) = radialLaw u)
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u))
    (μ : Measure (ℝ × NeutralHopSample T)) [IsProbabilityMeasure μ]
    (A : ReciprocalCoordinates) {V κ : ℝ} (hV : 0 < V) (hk : 0 < κ)
    (hop : μ.map timedHop = (radialLaw u).prod (heatStepLaw κ))
    (path : μ.map (fun p => p.2.1) = P) (n : ℕ) :
    Integrable (fun p => seamPhysicalHopCost A V p ^ n) μ := by
  let W (p : ℝ × NeutralHopSample T) := latticeHeatChord A V (timedHop p).1 (timedHop p).2
  let G := @latticeCostAfter T A V
  let R (p : ℝ × NeutralHopSample T) := p.2.1
  have mW : Measurable W := (lattice_heat_chord_measurable A V).comp measurable_timedHop
  have mG := after_cost_measurable hT.le A V
  have hW : Integrable (fun p => W p ^ n) μ := by
    apply (integrable_map_measure ((lattice_heat_chord_measurable A V).pow_const n).aestronglyMeasurable
      measurable_timedHop.aemeasurable).mp
    rw [hop]
    exact seam_pair_wilson_moments hmom A hk hV n
  obtain ⟨C, cap⟩ := after_cost_bounds hT.le A hV
  have hclock := seam_stationary_clock_moments hT P u hstat hmom C n
  have hmR : Measurable R := measurable_fst.comp measurable_snd
  have hi : Integrable (fun p => coulombClock C (R p) ^ n) μ := by
    apply (integrable_map_measure ((measurable_coulomb_clock hT.le C).pow_const n).aestronglyMeasurable
      hmR.aemeasurable).mp
    rw [path]
    exact hclock
  have hG : Integrable (fun p => G p ^ n) μ := by
    apply hi.mono' (mG.pow_const n).aestronglyMeasurable
    refine Eventually.of_forall fun p => ?_
    have hnn := (cap p).1
    rw [Real.norm_of_nonneg (pow_nonneg hnn _)]
    exact pow_le_pow_left₀ hnn (cap p).2 _
  have w0 (p : ℝ × NeutralHopSample T) : 0 ≤ W p := lattice_heat_chord_nonneg A hV _ _
  have g0 (p : ℝ × NeutralHopSample T) : 0 ≤ G p := (cap p).1
  apply ((hW.add hG).const_mul ((2 : ℝ) ^ n)).mono' ((mW.add mG).pow_const n).aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  change ‖(W p + G p) ^ n‖ ≤ 2 ^ n * (W p ^ n + G p ^ n)
  rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (w0 p) (g0 p)) _)]
  rcases le_total (W p) (G p) with h | h
  · calc
      _ ≤ (2 * G p) ^ n := pow_le_pow_left₀ (add_nonneg (w0 p) (g0 p)) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left (pow_nonneg (w0 p) _)
  · calc
      _ ≤ (2 * W p) ^ n := pow_le_pow_left₀ (add_nonneg (w0 p) (g0 p)) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_right (pow_nonneg (g0 p) _)

/-- The finite mixed endpoint weight preserves every electric moment of
the actual full lattice one-hop charge cost. The moment derivatives are
taken in the physical nonnegative squared-charge variable. -/
theorem seam_mixed_hop_electric_orders {T : ℝ} (hT : 0 < T)
    (P : Measure (RadialHistory T)) [IsProbabilityMeasure P]
    {j E : ℝ} {u g : ℝ → ℝ} [IsProbabilityMeasure (radialLaw u)]
    (hU : NormalizedDirichletMode j E u g) (hp : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < u r)
    (hstat : ∀ t ∈ Icc (0 : ℝ) T, P.map (fun r => r.val t) = radialLaw u)
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u))
    (μ : Measure (ℝ × NeutralHopSample T)) [IsProbabilityMeasure μ]
    (A : ReciprocalCoordinates) {V κ : ℝ} (hV : 0 < V) (hk : 0 < κ)
    (hop : μ.map timedHop = (radialLaw u).prod (heatStepLaw κ))
    (path : μ.map (fun p => p.2.1) = P) :
    let ν := seamMixedHopMeasure u μ
    let X := @seamPhysicalHopCost T A V
    IsFiniteMeasure ν ∧ (∀ e : ℝ, Integrable (fun p => exp (-(e ^ 2 * X p))) ν) ∧
      (∀ n : ℕ, Integrable (fun p => X p ^ n) ν) ∧
      ∀ n : ℕ, iteratedDerivWithin n (fun z : ℝ => ∫ p, exp (-(z * X p)) ∂ν) (Ici 0) 0 =
        (-1 : ℝ) ^ n * ∫ p, X p ^ n ∂ν := by
  intro ν X
  let R (p : ℝ × NeutralHopSample T) := (timedHop p).1
  let W := seamMixedReadout u ∘ R
  letI := heat_step_probability hk
  have mR : Measurable R := measurable_fst.comp measurable_timedHop
  have hR : μ.map R = radialLaw u := by
    change μ.map (Prod.fst ∘ timedHop) = _
    rw [← Measure.map_map measurable_fst measurable_timedHop, hop, Measure.map_fst_prod, measure_univ, one_smul]
  have mW₀ := seam_mixed_readout_aestronglyMeasurable hU
  have mW₁ : AEStronglyMeasurable (seamMixedReadout u) (μ.map R) := hR.symm ▸ mW₀
  have mW : AEStronglyMeasurable W μ := mW₁.comp_aemeasurable mR.aemeasurable
  have hW2 : Integrable (fun p => W p ^ 2) μ := by
    apply (integrable_map_measure (mW₁.pow 2) mR.aemeasurable).mp
    rw [hR]
    exact (seam_mixed_readout_L2 hU hp).1
  have w0 (p : ℝ × NeutralHopSample T) : 0 ≤ W p := seam_mixed_readout_nonneg u _
  have hW1 : Integrable W μ := by
    apply ((integrable_const (1 : ℝ)).add hW2).mono' mW
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_of_nonneg (w0 p)]
    change W p ≤ 1 + W p ^ 2
    nlinarith [sq_nonneg (W p - 1)]
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hW1.2
  have hW := (memLp_two_iff_integrable_sq mW).2 hW2
  have mX := seam_physical_hop_cost_measurable hT.le A V
  have x0 := seam_physical_hop_cost_nonneg hT.le A hV
  have hI (n : ℕ) : Integrable (fun p => X p ^ n) μ :=
    seam_charged_hop_cost_moment hT P u hstat hmom μ A hV hk hop path n
  have hMix (n : ℕ) : Integrable (fun p => X p ^ n) ν := by
    rw [show ν = μ.withDensity (fun p => ENNReal.ofReal (W p)) by rfl,
      integrable_withDensity_iff_integrable_smul₀' mW.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hx2 : Integrable (fun p => (X p ^ n) ^ 2) μ := by simpa only [← pow_mul] using hI (n * 2)
    have hX := (memLp_two_iff_integrable_sq (mX.pow_const n).aestronglyMeasurable).2 hx2
    apply (hW.integrable_mul hX).congr
    exact Eventually.of_forall fun p => by simp only [ENNReal.toReal_ofReal (w0 p), smul_eq_mul, Pi.mul_apply, X]
  refine ⟨inferInstance, ?_, hMix, ?_⟩
  · intro e
    refine (integrable_const (1 : ℝ)).mono' (by unfold X seamPhysicalHopCost; exact
      ((measurable_const.mul mX).neg.exp).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg e) (x0 p)))
  · intro n
    exact laplace_charge_jet_of_finite_moments ν mX x0 (N := n) (fun k _ => hMix k) n le_rfl

end UV.SeamAngular
