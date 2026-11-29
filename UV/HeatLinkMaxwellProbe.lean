import UV.HeatLinkPhotonSource
import UV.HeatLinkOpenSource

/-! Linear transverse Maxwell probes on the common period-2π four-torus.
The real Schwartz tests are paired with the original undamped field before
readout. The spinor inverse and vacuum can depend on that same field. -/

noncomputable section
open MeasureTheory Real Filter Set ProbabilityTheory UV.SectorPlane UV.NextCurvatureLaw
open UV.ContinueCurvatureGaussian UV.ExtendCurvaturePotential UV.ResumeCurvatureDistributions
open UV.ResumeCurvatureRawBounds UV.HeatLinkGround UV.HeatLinkMarks UV.HeatLinkProbe
open UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawIdentity
open scoped Topology NNReal
attribute [local instance] Measure.Subtype.measureSpace
namespace UV.HeatLinkMaxwell

def probeWeight (φ : Fin 4 → SchwartzTest) (i : ModeSlot 4) : ℝ :=
  if i.2.1=0 then ∑ c : Fin 4, modeTestPair i.1 (φ c) *
    (sqrt 2*compressedMaxwellWeight (fun _ => 1) (phaseVector i.1) (osAxis c) i.2.2) else 0

theorem probe_weight_bound (φ : Fin 4 → SchwartzTest) :
    ∃ C : ℝ, 0≤C ∧ ∀ i, |probeWeight φ i| ≤ C*rawRegularization i.1 := by
  let B := fun c : Fin 4 => ‖testPeriodicPair (ellipticTestCube (φ c))‖*sqrt 2
  refine ⟨∑ c, B c*sqrt 2, Finset.sum_nonneg (fun c _ => by dsimp [B]; positivity), fun i => ?_⟩
  unfold probeWeight
  split
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro c _
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    have h := mul_le_of_le_one_right (sqrt_nonneg 2) (component_weight i.1 (osAxis c) i.2.2)
    calc
      _ ≤ (B c*rawRegularization i.1)*sqrt 2 := mul_le_mul
        (modeTestPair_bound _ _) h (mul_nonneg (sqrt_nonneg _) (abs_nonneg _))
        (mul_nonneg (by dsimp [B]; positivity) (rawRegularization_nonneg _))
      _ = _ := by ring
  · simp only [abs_zero]
    exact mul_nonneg (Finset.sum_nonneg (fun c _ => by dsimp [B]; positivity)) (rawRegularization_nonneg _)

theorem weight_squares (φ : Fin 4 → SchwartzTest) : Summable (fun i => (probeWeight φ i)^2) := by
  obtain ⟨C,_,h⟩ := probe_weight_bound φ
  have hr : Summable (fun i : ModeSlot 4 => rawRegularization i.1) := by
    apply (summable_prod_of_nonneg (fun i : ModeSlot 4 => rawRegularization_nonneg i.1)).2
    refine ⟨fun _ => summable_of_finite_support (Set.toFinite _), ?_⟩
    simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    exact rawRegularization_summable.mul_left _
  have hs := (hr.mul_left C).of_nonneg_of_le (fun i => abs_nonneg (probeWeight φ i)) h
  apply (hs.mul_left (∑' i, |probeWeight φ i|)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro i
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right (hs.le_tsum i (fun j _ => abs_nonneg _)) (abs_nonneg _)

def photonProbe (φ : Fin 4 → SchwartzTest) (X : Sample) := ∑' i, probeWeight φ i*sample X i

private theorem probe_sample_summable (φ : Fin 4 → SchwartzTest) (X : Sample) :
    Summable (fun i => probeWeight φ i*sample X i) := by
  obtain ⟨C,_,h⟩ := probe_weight_bound φ
  apply Summable.of_norm
  apply ((sample_summable X).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  rw [Real.norm_eq_abs, abs_mul]
  change _ ≤ C*(rawRegularization i.1*|sample X i|)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

theorem probe_measurable (φ : Fin 4 → SchwartzTest) : Measurable (photonProbe φ) := by
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (ModeSlot 4)))
    (fun s => Finset.measurable_sum s fun i _ => (sample_meas i).const_mul (probeWeight φ i))
  exact tendsto_pi_nhds.mpr (fun X => (probe_sample_summable φ X).hasSum)

theorem probe_cutoff_limit (φ : Fin 4 → SchwartzTest) : ∀ᵐ X ∂commonGaussian 4,
    Tendsto (fun R : ℝ => finiteLinear (readoutSlots R) (probeWeight φ) X) atTop (𝓝 (photonProbe φ X)) := by
  filter_upwards [regular_ae] with X hX
  have hs := (probe_sample_summable φ X).hasSum.comp readoutSlots_cofinal
  simpa only [finiteLinear,photonProbe,sample,if_pos hX] using hs

theorem photon_probe_law (φ : Fin 4 → SchwartzTest) :
    (commonGaussian 4).map (photonProbe φ) = gaussianReal 0
      ⟨(∑' i, (probeWeight φ i)^2)/2, div_nonneg (tsum_nonneg fun _ => sq_nonneg _) zero_le_two⟩ := by
  exact gaussian_of_aemeasurable_cutoff_limit readoutSlots readoutSlots_cofinal _ _
    (probe_measurable φ) (weight_squares φ) (probe_cutoff_limit φ)

theorem probe_cutoff (φ : Fin 4 → SchwartzTest) (s : Finset MeanZeroMode) (X : Sample) :
    finiteLinear (s.product Finset.univ) (probeWeight φ) X =
      ∑ k ∈ s, ∑ c, modeTestPair k (φ c) * rawCoefficient k (osAxis c) X := by
  classical
  unfold finiteLinear
  calc
    _ = ∑ k ∈ s, ∑ j : Fin 2 × Fin 4, probeWeight φ (k,j) * X (k,j) := Finset.sum_product s _ _
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro k _
  simp [Fintype.sum_prod_type,probeWeight,rawCoefficient,compressedGaussianPhoton,
    slot,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

end UV.HeatLinkMaxwell
