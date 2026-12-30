import UV.ScalarWeakLimit
import UV.SectorPlaneResolventProduct

/-! A bare shell boundary plus a locally bounded subtraction gives the unsigned weak limit even on tests meeting the axial hyperplane. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


theorem Plane.unsigned_remainder (d : Plane E) (ε : Evolution) (m : ℝ)
    {K : Height → ℝ → ℂ} {F : ℝ → ℂ} (H : d.ShellKernelBounds ε (m ^ 2) K F)
    {f : RawProbe} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun h : Height => ∫ q : MassiveMomentum, f q *
      ((K h (shellSquare q.1 q.2) - K h (m ^ 2)) * d.poleCoefficient ε h (massiveD m q)))
      poleBoundaryHeights (𝓝 (∫ q, f q *
        ((F (shellSquare q.1 q.2) - F (m ^ 2)) * (massiveD m q : ℂ)⁻¹))) := by
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuousOn shellSquare_continuous.continuousOn
  obtain ⟨C, _, hB⟩ := H.local_bound R
  apply tendsto_integral_filter_of_dominated_convergence (fun q => C*‖f q‖) _ _
    ((hf.integrable_of_hasCompactSupport hs).norm.const_mul C)
  · filter_upwards [massiveD_nonzero_ae m] with q hn
    exact (((H.boundary _).sub (H.boundary (m ^ 2))).mul
      (d.pole_coefficient_off_shell_limit ε hn)).const_mul _
  · exact Eventually.of_forall fun h => (hf.mul
      ((((H.continuous_heights h).comp shellSquare_continuous).sub continuous_const).mul
        ((d.pole_coefficient_continuous ε h).comp (massiveD_continuous m)))).aestronglyMeasurable
  · filter_upwards [hB] with h hb
    refine Eventually.of_forall fun q => ?_
    by_cases hq : f q = 0
    · simp [hq]
    rw [norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb _ (hR q (subset_tsupport f hq))) (norm_nonneg _)

theorem Plane.unsigned_limit (d : Plane E) (ε : Evolution) {m : ℝ} (hm : 0 ≤ m)
    {K : Height → ℝ → ℂ} {F : ℝ → ℂ} (H : d.ShellKernelBounds ε (m ^ 2) K F)
    {f : RawProbe} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    Tendsto (fun h : Height => ∫ q, f q *
      (K h (shellSquare q.1 q.2) * d.poleCoefficient ε h (massiveD m q))) poleBoundaryHeights
      (𝓝 (F (m^2) * bareComplexShellBoundary (d.eta ε) m f +
        ∫ q, f q * ((F (shellSquare q.1 q.2) - F (m ^ 2)) * (massiveD m q : ℂ)⁻¹))) := by
  refine (((H.boundary (m^2)).mul (d.bare_complex_shell_boundary ε hm hf hs)).add
    (d.unsigned_remainder ε m H hf.continuous hs)).congr fun h => ?_
  have hP := (d.pole_coefficient_continuous ε h).comp (massiveD_continuous m)
  have hi := ((hf.continuous.mul hP).integrable_of_hasCompactSupport
    (μ:=volume) hs.mul_right).const_mul (K h (m^2))
  have hj := (hf.continuous.mul ((((H.continuous_heights h).comp shellSquare_continuous).sub
    (continuous_const (y:=K h (m^2)))).mul hP)).integrable_of_hasCompactSupport
    (μ:=volume) hs.mul_right
  dsimp only [Function.comp_apply] at hi hj
  rw [← integral_const_mul,←integral_add hi hj]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by dsimp only; ring

end UV.SectorPlane
