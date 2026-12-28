import UV.ZeroCellPeriod

/-! The normalized error is bounded uniformly in the offset whenever the summed derivatives are bounded uniformly in that offset. No contour displacement is required. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open private unitGrid unit_volume from UV.RelativeChordConstantVolume
open UV.HeatLinkMarks

theorem coordinate_small {y : V} (hy : y ∈ ZSpan.fundamentalDomain unitGrid) (i : Fin 4) :
    ‖y i‖ ≤ 1 := by
  have hi : unitGrid.repr y i ∈ Ico (0:ℝ) 1 := hy i
  have he : unitGrid.repr y i = y i := by
    unfold unitGrid
    rw [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
    simp [EuclideanSpace.inner_single_left]
  rw [he] at hi
  exact (Real.norm_of_nonneg hi.1).le.trans hi.2.le

theorem grid_error {d A : ℝ} (hd : 0 < d) (ha : 0≤A) {f : V → ℂ} (hf : Integrable f)
    (hsum : ∀ a : V,Summable (fun k => f (boxMomentum d k+a)))
    {n : ℕ} (hb : ∀ x i, Ladder (n+1) (lineAt (series d f) x i) A) :
    ‖series d f 0 - ∫ z,f z‖ ≤ 4 * A * d^(n+1) := by
  let μ := cellVolume unitGrid
  have hm : μ.real univ = 1 := by
    simpa only [μ,cellVolume,Measure.real,Measure.restrict_apply_univ] using unit_volume
  let g := fun y : V => series d f 0 - series d f (d • y)
  have he : ∀ᵐ y ∂μ, ‖g y‖ ≤ 4 * A * d^(n+1) := by
    filter_upwards [ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet unitGrid)] with y hy
    unfold g
    rw [norm_sub_rev]
    have hu (i : Fin 4) : ‖(d • y) i‖ ≤ d := by
      rw [PiLp.smul_apply,norm_smul,Real.norm_of_nonneg hd.le]
      exact mul_le_of_le_one_right hd.le (coordinate_small hy i)
    simpa only [zero_add] using grid_oscillation hd ha (grid_period d f) hb 0 (d • y) hu
  have hmeas : AEStronglyMeasurable g μ := by
    have hf' (k : TorusMode) : AEStronglyMeasurable
        (fun y => f (boxMomentum d k + d • y)) μ :=
      (((hf.comp_add_left (boxMomentum d k)).comp_smul hd.ne').aestronglyMeasurable.restrict)
    have ht : AEStronglyMeasurable (fun y => ∑' k,f (boxMomentum d k + d • y)) μ :=
      aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset TorusMode))
        (f:=fun s y => ∑ k∈s,f (boxMomentum d k+d • y))
        (fun s => (Finset.aemeasurable_fun_sum s (fun i _ => (hf' i).aemeasurable)).aestronglyMeasurable)
        (ae_of_all _ fun y => (hsum (d • y)).hasSum)
    exact aestronglyMeasurable_const.sub (ht.const_smul (d^4))
  have hg : Integrable g μ := (integrable_const _).mono' hmeas he
  have hh : Integrable (fun y => series d f (d • y)) μ := by
    simpa only [g,sub_sub_cancel,Pi.sub_def] using
      (integrable_const (series d f 0)).sub hg
  have h := norm_integral_le_of_norm_le_const he
  unfold g at h
  rw [integral_sub (integrable_const _) hh,integral_const,hm,one_smul,mul_one] at h
  rwa [←cell_average hd hf]

end UV.ChargedGrid