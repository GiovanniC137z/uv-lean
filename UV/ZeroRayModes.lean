import UV.ZeroAxialGrid

/-! Actual lattice labels of all axial photon probes. The geometric-time
coordinate is slot zero. The probe travels in direction e₁. -/
noncomputable section
open UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
namespace UV.MarkedRay

def externalQ (t : ℝ) := heatSectorCoordinates (softRayMomentum t)

def rayMode (n : ℕ) : TorusMode := fun i => if i = 1 then (n : ℤ) else 0

theorem ray_mode (R : ℝ) (n : ℕ) :
    boxMomentum R⁻¹ (rayMode n) = externalQ (n / R) := by
  rw [externalQ,locked_ray]
  ext i
  by_cases hi : i = 1
  · subst i
    simp [boxMomentum,ChargedDirichlet.modeVector,rayMode,osAxis,
      EuclideanSpace.single_apply,div_eq_mul_inv,mul_comm]
  · simp [boxMomentum,ChargedDirichlet.modeVector,rayMode,osAxis,
      EuclideanSpace.single_apply,hi,Ne.symm hi]

theorem four_nonzero_modes {R : ℝ} (hR : 0 < R) (j : Fin 4) :
    boxMomentum R⁻¹ (rayMode (j.val+1)) = externalQ (softRayIndex j / R) ∧
      externalQ (softRayIndex j / R) ≠ 0 := by
  refine ⟨by simpa [softRayIndex] using ray_mode R (j.val+1),?_⟩
  rw [externalQ,locked_ray]
  exact smul_ne_zero (div_pos (softRayIndex_pos j) hR).ne'
    (norm_pos_iff.mp (by rw [(osAxis 1).property]; exact zero_lt_one))

end UV.MarkedRay