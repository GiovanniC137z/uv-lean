import UV.HeatLinkCoverWilson

/-! Pass from uniform entry estimates to the spin operator norm with its four-dimensional Hilbert space normalization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
open Periodic
local notation "μ₀" => (volume.prod (Measure.count : Measure (Fin 4)) : Measure SpinPoint)
local notation "H₀" => Lp ℂ 2 μ₀
variable {b : Frame} {a m v η : ℝ} {A : V → V}

open scoped Matrix.Norms.L2Operator

theorem spin_bound {D : DiracMatrix} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖D i j‖ ≤ c) :
    ‖D‖ ≤ 4*c := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖Matrix.toEuclideanLin D u‖^2 ≤ _
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 4, (4*c^2) * ‖u‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.toEuclideanLin_apply]
      change ‖∑ j,D i j * u j‖^2 ≤ _
      have t := norm_sum_le (Finset.univ : Finset (Fin 4)) (fun j => D i j * u j)
      simp only [norm_mul] at t
      apply (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
      apply (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖D i j‖) (fun j => ‖u j‖)).trans
      rw [←EuclideanSpace.norm_sq_eq u]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply (Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq
      simp
    _ = _ := by simp; ring

end UV.SlabPhoton.Cover
