import UV.ZeroRayTrace
import UV.ZeroRayVariance

/-! Cubic cancellation before the growing-volume factor is inserted.
There is no assumption on derivatives of an infinite sum. The third
difference is taken on each spin trace and summed afterwards. -/

noncomputable section
open Filter MeasureTheory Real UV.HeatMaxwell UV.FurtherCurvatureShell UV.RayDifference
open scoped Topology
namespace UV.RelativeSoft

set_option maxHeartbeats 800000

theorem ray_sum {κ m R : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hR : 0 < R)
    (α z : ℝ) (r : Depth) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k => z ^ 2 / (2 * π / R⁻¹) ^ 4 *
      radialTrace m (softDepthWidth κ α r) r (boxMomentum R⁻¹ k) t)
      (rayBox κ α m z R r t) := by
  have hs : 0 < softDepthWidth κ α r := sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  have hi := ((relative_chord_polarization_integrable (inv_pos.mpr hR) hm hs 1
    softTransverse (t • axis.val)).2.of_norm.hasSum.mul_left (exp (-(2 * (r : ℝ) * t)))).mul_left
      (z ^ 2 / (2 * π / R⁻¹) ^ 4)
  have hp : heatSectorCoordinates (softRayMomentum t) = t • axis.val := by
    rw [softRayMomentum, map_smul]
    rfl
  unfold rayBox boxPolarization
  rw [hp, norm_smul, axis.property, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
  convert hi using 1
  ring

theorem cubic_difference {κ α m : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) (z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ r : Depth,
      |∑ j, softRayWeight j * sampledRay κ α m z R j r| ≤
        C * ((r : ℝ)⁻¹) ^ (N + N) / R ^ 3 := by
  obtain ⟨A,hA,H⟩ := radialTrace_good hκ hα hm hN
  obtain ⟨B,hB,hb⟩ := packet_per_volume
  refine ⟨z ^ 2 * A * B, by positivity, ?_⟩
  intro R hR r
  have hp := zero_lt_one.trans_le hR
  have hr := r.property.1
  let d := R⁻¹
  have hd : 0 < d := inv_pos.mpr hp
  have h1 : d ≤ 1 := inv_le_one_of_one_le₀ hR
  let b := z ^ 2 / (2 * π / d) ^ 4
  let f := fun k : TorusMode => radialTrace m (softDepthWidth κ α r) r (boxMomentum d k)
  let g := fun k : TorusMode =>
    b * f k d - 3 * (b * f k (2*d)) + 3 * (b * f k (3*d)) - b * f k (4*d)
  have hs (t : ℝ) (ht : 0 ≤ t) :
      HasSum (fun k => b * f k t) (rayBox κ α m z R r t) := ray_sum hκ hm hp α z r ht
  have sg : HasSum g (∑ j, softRayWeight j * sampledRay κ α m z R j r) := by
    have h := (((hs d hd.le).sub ((hs (2*d) (by positivity)).mul_left 3)).add
      ((hs (3*d) (by positivity)).mul_left 3)).sub (hs (4*d) (by positivity))
    have he : (∑ j, softRayWeight j * sampledRay κ α m z R j r) =
        rayBox κ α m z R r d - 3 * rayBox κ α m z R r (2*d) +
        3 * rayBox κ α m z R r (3*d) - rayBox κ α m z R r (4*d) := by
      norm_num [Fin.sum_univ_four, softRayWeight, sampledRay, softRayIndex, div_eq_mul_inv, d]
      <;> ring
    rw [he]
    exact h
  obtain ⟨hi,hl⟩ := hb d hd h1
  let M := b * A * ((r : ℝ)⁻¹) ^ (N + N) * d ^ 3
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hg (k : TorusMode) : ‖g k‖ ≤ M * normalPacketWeight (boxMomentum d k) := by
    have he : g k = b * (f k d - 3 * f k (2*d) + 3 * f k (3*d) - f k (4*d)) := by
      unfold g
      ring
    rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb0]
    exact (mul_le_mul_of_nonneg_left (four_samples (H r (boxMomentum d k)) hd.le h1) hb0).trans_eq
      (by unfold M; ring)
  have hsum := sg.summable.norm.tsum_le_tsum hg (hi.mul_left M)
  rw [tsum_mul_left] at hsum
  rw [← sg.tsum_eq, ← Real.norm_eq_abs]
  refine ((norm_tsum_le_tsum_norm sg.summable.norm).trans hsum).trans ?_
  calc
    _ = z ^ 2 * A * ((r : ℝ)⁻¹) ^ (N + N) * d ^ 3 *
        ((∑' k, normalPacketWeight (boxMomentum d k)) / (2 * π / d) ^ 4) := by
      unfold M b
      ring
    _ ≤ z ^ 2 * A * ((r : ℝ)⁻¹) ^ (N + N) * d ^ 3 * B :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by unfold d; rw [inv_pow]; ring

end UV.RelativeSoft
