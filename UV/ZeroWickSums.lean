import UV.ZeroPositionChord
import UV.ZeroMarkedContractions

/-! Physical mode contraction, with C(p)/V on the two unshifted
photon slots and a separate factor 1/V on the trace over charged
momenta.  The denominator at the photon zero mode gives zero. -/

noncomputable section
open MeasureTheory Real UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
open UV.FurtherCurvatureShell
namespace UV.MarkedRay

set_option maxHeartbeats 1200000

def boxVol (R : ℝ) := (2 * π * R) ^ 4

def contractPair (R : ℝ) (T : OSFourSpace → OSFourSpace → ℝ) : ℝ :=
  ∑' a, (‖boxMomentum R⁻¹ a‖ ^ 2)⁻¹ / boxVol R *
    ((∑' b, T (boxMomentum R⁻¹ a) (boxMomentum R⁻¹ b)) / boxVol R)

def twoSource (κ α m z : ℝ) (E : Frame) (r : Depth) (p k : OSFourSpace) :=
  z ^ 2 * exp (-(2 * (r : ℝ) * ‖p‖)) *
    ∑ i, positionPolarization m (softDepthWidth κ α r) (E p i) p k

def fourSource (N : ℕ) (κ α m z : ℝ) (E : Frame) (q : OSFourSpace) (r : Depth)
    (p k : OSFourSpace) :=
  z ^ 4 * exp (-(2 * (r : ℝ) * ‖q‖)) * exp (-(2 * (r : ℝ) * ‖p‖)) *
    ∑ i, positionLog N m (softDepthWidth κ α r)
      ![softTransverse,softTransverse,E p i,E p i] ![q,-q,p,-p] k

/-- Pass from the two absolutely summable independent loops to a
polarization trace followed by the Maxwell contraction. -/
theorem pair_density {R : ℝ} (r : Depth) (F : Kernel) (T : OSFourSpace → OSFourSpace → ℝ)
    (ht : ∀ p k, T p k = 2 * exp (-(2 * (r : ℝ) * ‖p‖)) * F r p k)
    (hs : Summable (loopTerm R⁻¹ F r)) :
    contractPair R T = 2 * loopDensity R⁻¹ F r := by
  rw [contractPair, loopDensity, hs.tsum_prod, div_inv_eq_mul, ← tsum_div_const, ← tsum_div_const,
    ← tsum_mul_left]
  apply tsum_congr
  intro a
  have he (b : TorusMode) :
      (‖boxMomentum R⁻¹ a‖ ^ 2)⁻¹ / boxVol R *
        (T (boxMomentum R⁻¹ a) (boxMomentum R⁻¹ b) / boxVol R) =
      2 * (loopTerm R⁻¹ F r (a,b) / boxVol R / boxVol R) := by
    rw [ht]
    simp only [loopTerm, photon]
    ring
  have hh := congrArg (fun f : TorusMode → ℝ => ∑' b, f b) (funext he)
  simpa only [tsum_mul_left, tsum_div_const, boxVol] using hh

variable {κ α m R : ℝ}

theorem two_contraction (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (z : ℝ) (E : Frame) (hR : 1 ≤ R) (r : Depth) :
    boxVol R / 2 * contractPair R (twoSource κ α m z E r) = vacuumTerm κ α m z E R r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * α)
  obtain ⟨C,hC,H⟩ := vacuum_cost hκ hα hm hN.le z
  obtain ⟨_,_,H'⟩ := double_sum hC N 6
  have hs := (H' _ (inv_pos.mpr (zero_lt_one.trans_le hR)) (inv_le_one_of_one_le₀ hR)
    _ (H E) r).1.of_norm
  have hσ : 0 < softDepthWidth κ α r := sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  rw [pair_density r _ _ _ hs, vacuumTerm, boxVol]
  · ring
  · intro p k
    simp only [twoSource, position_polarization hσ, vacuumKernel]
    ring

theorem four_contraction (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (z : ℝ) (E : Frame) (hR : 1 ≤ R) (j : Fin 4) (r : Depth) {n : ℕ} (hn : 4 ≤ n) :
    contractPair R (fourSource n κ α m z E
      (heatSectorCoordinates (softRayMomentum (softRayIndex j / R))) r) / 2 =
      responseTerm κ α m z E R j r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * α)
  obtain ⟨C,hC,H⟩ := response_cost hκ hα hm hN.le z
  obtain ⟨_,_,H'⟩ := double_sum hC (N * 4) 24
  have hp := zero_lt_one.trans_le hR
  let q := heatSectorCoordinates (softRayMomentum (softRayIndex j / R))
  have hq : ‖q‖ ≤ 4 := by
    unfold q
    rw [LinearIsometryEquiv.norm_map, softRayMomentum_norm,
      abs_of_pos (div_pos (softRayIndex_pos j) hp), div_le_iff₀ hp]
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    unfold softRayIndex
    linarith
  have hs := (H' _ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hR) _ (H E q hq) r).1.of_norm
  have hσ : 0 < softDepthWidth κ α r := sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  rw [pair_density r _ _ _ hs, responseTerm]
  · change 2 * loopDensity _ _ _ / 2 = loopDensity _ _ _
    unfold q
    ring
  · intro p k
    simp only [fourSource, position_log hn hσ, responseKernel, q]
    ring

end UV.MarkedRay
