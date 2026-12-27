import UV.RelativeChordSoftLimit
import UV.ContinueRelativeVariance
import Mathlib.Tactic

/-! A real orthonormal frame on the nonzero reciprocal modes.  Three
signed coordinate permutations give the whole transverse projector.
Coordinate zero is the geometric-time momentum component, and the
external ray and polarization use spatial coordinates one and two. -/

noncomputable section
open UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
open scoped RealInnerProductSpace
namespace UV.MarkedRay

set_option maxHeartbeats 1600000

abbrev Frame := OSFourSpace → Fin 3 → ConeUnitDirection

def twist (p : OSFourSpace) (i : Fin 3) : OSFourSpace :=
  ![WithLp.toLp 2 ![-p 1, p 0, -p 3, p 2],
    WithLp.toLp 2 ![-p 2, p 3, p 0, -p 1],
    WithLp.toLp 2 ![-p 3, -p 2, p 1, p 0]] i

theorem twist_transverse (p : OSFourSpace) (i : Fin 3) : ⟪p, twist p i⟫ = 0 := by
  fin_cases i <;> simp [twist, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ] <;> ring

theorem twist_gram (p : OSFourSpace) (i j : Fin 3) :
    ⟪twist p i, twist p j⟫ = if i = j then ‖p‖ ^ 2 else 0 := by
  rw [← real_inner_self_eq_norm_sq]
  fin_cases i <;> fin_cases j <;>
    simp [twist, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ] <;> ring

theorem twist_norm (p : OSFourSpace) (i : Fin 3) : ‖twist p i‖ = ‖p‖ := by
  have h := twist_gram p i i
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem twist_resolution (p u v : OSFourSpace) :
    ∑ i, ⟪u, twist p i⟫ * ⟪v, twist p i⟫ =
      ‖p‖ ^ 2 * ⟪u,v⟫ - ⟪u,p⟫ * ⟪v,p⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp [twist, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ]
  ring

/-- The value at zero is unused, since the photon zero mode vanishes. -/
def maxwellFrame : Frame := fun p i =>
  if hp : p = 0 then softTransverse else
    ⟨heatSectorCoordinates.symm (‖p‖⁻¹ • twist p i), by
      rw [heatSectorCoordinates.symm.norm_map, norm_smul, twist_norm, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]⟩

theorem maxwell_frame_value {p : OSFourSpace} (hp : p ≠ 0) (i : Fin 3) :
    (lockedUnit (maxwellFrame p i)).val = ‖p‖⁻¹ • twist p i := by
  change heatSectorCoordinates (maxwellFrame p i).val = _
  simp only [maxwellFrame, dif_neg hp, LinearIsometryEquiv.apply_symm_apply]

theorem maxwell_frame_orthogonal {p : OSFourSpace} (hp : p ≠ 0) (i j : Fin 3) :
    ⟪p, (lockedUnit (maxwellFrame p i)).val⟫ = 0 ∧
    ⟪(lockedUnit (maxwellFrame p i)).val, (lockedUnit (maxwellFrame p j)).val⟫ =
      if i = j then (1 : ℝ) else 0 := by
  have hn := norm_ne_zero_iff.mpr hp
  simp only [maxwell_frame_value hp, real_inner_smul_left, real_inner_smul_right,
    twist_transverse, twist_gram, mul_zero, true_and]
  split
  · field_simp
  · simp

/-- Test the sum on arbitrary vectors, including longitudinal components. -/
theorem maxwell_resolution {p : OSFourSpace} (hp : p ≠ 0) (u v : OSFourSpace) :
    ∑ i, ⟪u,(lockedUnit (maxwellFrame p i)).val⟫ * ⟪v,(lockedUnit (maxwellFrame p i)).val⟫ =
      ⟪u,v⟫ - ⟪u,p⟫ * ⟪v,p⟫ / ‖p‖ ^ 2 := by
  have hn := norm_ne_zero_iff.mpr hp
  simp only [maxwell_frame_value hp, real_inner_smul_right]
  calc
    _ = ‖p‖⁻¹ ^ 2 * ∑ i, ⟪u, twist p i⟫ * ⟪v, twist p i⟫ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [twist_resolution]; field_simp

end UV.MarkedRay
