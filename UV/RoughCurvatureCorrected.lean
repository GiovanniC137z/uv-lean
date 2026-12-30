import UV.CompletionRoughCurvatureAEMeasurable
import UV.ManuscriptReviewNovCurvature

/-! The corrected rough-curvature statement with its one-insertion clause,
including the contrast with bare curvature in the very same radial variables. -/
noncomputable section
open Real MeasureTheory Set Filter
open UV.ExpandedNormalWord UV.ExpandedPositiveHeatGreen UV.RoughCurvature
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ENNReal BigOperators
namespace UV.RoughCurvatureAE

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The angular diagonal vanishes pointwise on one common conull set,
for every angular index and every duration. -/
theorem zero_mean_one_insertion (b : ℝ → AngularProfile)
    (h : ∀ᵐ r ∂radialMeasure, fourierCoeff (b r) 0 = 0) :
    (∀ᵐ r ∂radialMeasure, ∀ j t,
      ((r ^ (-2 : ℝ) : ℝ) : ℂ) * fourierCoeff (b r) (j - j) *
        (modeHeatKernel canonicalNormalWordSpectra j t r r : ℂ) = 0) ∧
      ∀ t, roughRadialOneInsertion canonicalNormalWordSpectra b t = 0 := by
  refine ⟨?_,rough_curvature_actual_one_insertion _ b h⟩
  filter_upwards [h] with r hr
  simp [hr]

/-- No angular profile regularity beyond the AE hypotheses is used.
The first inequality concerns absolute values before radial integration.
The second concerns the signed route integrals. -/
theorem rough_curvature_corrected {n : ℕ} (b : Fin (n+2) → ℝ → AngularProfile)
    (hm : ∀ i ℓ, AEMeasurable (fun r => fourierCoeff (b i r) ℓ) radialMeasure)
    (M : Fin (n+2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    let S := canonicalNormalWordSpectra
    let C := ENNReal.ofReal (((2/3)*sqrt (1+Real.pi^2/12))^(n+2) * ∏ i,M i)
    roughRadialDurationFirstCost S b ≤ C ∧ roughRadialSignedTraceCost S b ≤ C ∧
    (∀ k, Integrable (fun q : (Fin (n+2) → ℝ) × (Fin (n+2) → ℝ) =>
      roughRadialSignedIntegrand S b k q.1 q.2)
      ((Measure.pi (fun _ : Fin (n+2) => collarPositiveMeasure)).prod
        (Measure.pi (fun _ : Fin (n+2) => radialMeasure)))) ∧
    (∀ i t, roughRadialOneInsertion S (b i) t = 0) := by
  obtain ⟨a,s⟩ := rough_curvature_source_trace_bound_ae b hm M hM hb
  exact ⟨rough_curvature_duration_first_bound_ae b hm M hM hb,s,a,
    fun i => (zero_mean_one_insertion (b i) ((hb i).mono fun r hr => hr.1)).2⟩

/-- For a fixed angular profile at each vertex, the original-coordinate
trace is exactly the depth integral. The exponent eight in the substitution
accounts only for the Jacobian, since the vertex powers are already in F. -/
theorem fixed_profile_green {n : ℕ} (b : Fin (n+1) → AngularProfile) :
    roughRadialGreenCost (fun i _ => b i) = roughCurvatureCost (fun i _ => b i) := by
  let I := Fin (n+1)
  let F := fun z : I → ℝ => ∑' k : I → ℤ, ENNReal.ofReal
    (collarCyclicWeight z (fun i => fourierCoeff (b i)) k)
  have mf : Measurable F := by
    apply Measurable.ennreal_tsum
    intro k
    apply Measurable.ennreal_ofReal
    unfold collarCyclicWeight
    apply Finset.measurable_prod
    intro i _
    exact ((show Measurable (fun z : I → ℝ => collarVertexWeight (z i)) from by
      unfold collarVertexWeight; fun_prop).mul measurable_const).mul
      (measurable_collarModeGreen_coordinates _ i (i+1))
  have eq := product_radial_change_unweighted (fun _ : I => 8) F mf
  norm_num [depthVertexWeight] at eq
  unfold roughCurvatureCost roughRadialGreenCost
  simp only [radial_measure_eq_open,collarPositiveMeasure,←Measure.restrict_pi_pi]
  refine Eq.trans ?_ eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))] with r hr
  have pos (i : I) : 0 < r i := (hr i (mem_univ i)).1
  dsimp only [F]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [radialCyclicWeight_depth r _ k pos,ENNReal.ofReal_mul
    (Finset.prod_nonneg fun i _ => rpow_nonneg (pos i).le _),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => rpow_nonneg (pos i).le _)]
  norm_num
  rfl

/-- Bare curvature diverges at every order at least two in the original
independent duration and radial measures, even for the actual heat family. -/
theorem bare_curvature_actual_diverges (n : ℕ) :
    roughRadialDurationFirstCost (n:=n+1) canonicalNormalWordSpectra
      (fun _ _ => Lp.const 2 _ (-12:ℂ)) = ⊤ := by
  rw [rough_radial_duration_first_eq_ae _ _ (by intros; exact aemeasurable_const),
    rough_radial_proper_eq_green,fixed_profile_green,bare_gaussian_curvature_diverges]

end UV.RoughCurvatureAE
