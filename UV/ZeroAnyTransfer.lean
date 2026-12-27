import UV.ZeroRelativeResult
import UV.ZeroRayModes

/-! The fixed-volume formula is valid at every positive axial transfer,
with no restriction on its size. Only the growing-box argument requires
bounds uniform on a fixed compact set of transfers. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real UV.SectorPlane UV.RelativeSoft
namespace UV.MarkedRay

def oneLoop (κ α m z R t : ℝ) :=
  loopDensity R⁻¹ (responseKernel κ α m z maxwellFrame (externalQ t))

def twoMarks (κ α m z R t : ℝ) (r : Depth) := rayBox κ α m z R r t

theorem any_wick (μ : Measure Depth) [IsProbabilityMeasure μ] {κ α m R : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ)
    (z : ℝ) (hR : 1 ≤ R) (t : ℝ) :
    MemLp (oneLoop κ α m z R t) 2 μ ∧
    MemLp (vacuumTerm κ α m z maxwellFrame R) 2 μ ∧
    MemLp (twoMarks κ α m z R t) 2 μ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * α)
  have hp := zero_lt_one.trans_le hR
  let q := externalQ t
  obtain ⟨C,hC,H⟩ := response_cost hκ hα hm hN.le z ‖q‖ (norm_nonneg _)
  obtain ⟨A,_,L⟩ := density_control hC (N * 4) 24
  obtain ⟨hu,hbu⟩ := L R⁻¹ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hR)
    _ (H maxwellFrame q le_rfl) (response_measurable hκ hm α z maxwellFrame q)
  obtain ⟨B,_,K⟩ := rayBox_bound hκ hα hm hN.le z |t| (abs_nonneg _)
  refine ⟨?_,(wick_integrable μ hκ hα hm hμ z maxwellFrame hR 0).2.1,?_⟩
  · exact ((inverse_L2 hμ (N * 4 + 26)).const_mul A).mono' hu.aestronglyMeasurable
      (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using hbu r)
  · exact ((inverse_L2 hμ N).const_mul B).mono'
      (rayBox_measurable hκ hm α z R t hp).aestronglyMeasurable
      (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using K R hR r t le_rfl)

end UV.MarkedRay