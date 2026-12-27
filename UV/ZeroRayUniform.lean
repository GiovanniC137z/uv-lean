import UV.ZeroRaySeries
import UV.ZeroRayCubic
import UV.ZeroMarkedContractions

/-! A simultaneous bound on the quartic contraction, the divided
vacuum term, and all four ray jets at every point of [0,4]. -/

noncomputable section
open Set MeasureTheory Real UV.FurtherCurvatureShell UV.RelativeSoft UV.RayDifference
namespace UV.MarkedRay

set_option maxHeartbeats 1200000

def extension (κ α m z R : ℝ) (r : Depth) (t : ℝ) :=
  ∑' k : TorusMode, z ^ 2 / (2 * π / R⁻¹) ^ 4 *
    radialTrace m (softDepthWidth κ α r) r (boxMomentum R⁻¹ k) t

variable {κ α m : ℝ} {N : ℕ}

theorem extension_agrees (hκ : 0 < κ) (hm : 0 < m) {R : ℝ} (hR : 0 < R)
    (α z : ℝ) (r : Depth) {t : ℝ} (ht : 0 ≤ t) :
    extension κ α m z R r t = rayBox κ α m z R r t :=
  (ray_sum hκ hm hR α z r ht).tsum_eq

theorem uniform_jets (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hN : 4 * α ≤ (N : ℝ)) (z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ r : Depth,
      Good 3 (extension κ α m z R r) (C * ((r : ℝ)⁻¹) ^ (N + N)) := by
  obtain ⟨A,hA,H⟩ := radialTrace_good hκ hα hm hN
  obtain ⟨B,hB,hb⟩ := packet_per_volume
  refine ⟨2 ^ 3 * z ^ 2 * A * B, by positivity, ?_⟩
  intro R hR r
  have hp := zero_lt_one.trans_le hR
  have hr := r.property.1
  obtain ⟨hi,hl⟩ := hb _ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hR)
  let b := z ^ 2 / (2 * π / R⁻¹) ^ 4
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hc := constant 3 b (le_of_eq (Real.norm_of_nonneg hb0))
  let M := 2 ^ 3 * b * A * ((r : ℝ)⁻¹) ^ (N + N)
  apply relax (series_good (hi.mul_left M) (f := fun k t => b *
    radialTrace m (softDepthWidth κ α r) r (boxMomentum R⁻¹ k) t) ?_)
  · rw [tsum_mul_left]
    calc
      _ = 2 ^ 3 * z ^ 2 * A * ((r : ℝ)⁻¹) ^ (N + N) *
          ((∑' k, normalPacketWeight (boxMomentum R⁻¹ k)) / (2 * π / R⁻¹) ^ 4) := by
        unfold M b
        ring
      _ ≤ 2 ^ 3 * z ^ 2 * A * ((r : ℝ)⁻¹) ^ (N + N) * B :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  · intro k
    exact relax (UV.RayDifference.mul hc (H r (boxMomentum R⁻¹ k))) (le_of_eq (by unfold M; ring))

theorem simultaneous_bound (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m) (z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ (E : Frame) (R : ℝ), 1 ≤ R → ∀ (r : Depth)
      (j : Fin 4) (a : ℕ), a ≤ 3 → ∀ t ∈ Icc (0 : ℝ) 4,
      |responseTerm κ α m z E R j r| + ((2*π*R)^4)⁻¹ * |vacuumTerm κ α m z E R r| +
        |iteratedDeriv a (extension κ α m z R r) t| ≤ C * (1 + ((r : ℝ)⁻¹) ^ L) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * α)
  obtain ⟨A,hA,ha⟩ := volume_response hκ hα hm hN.le z
  obtain ⟨B,hB,hb⟩ := volume_vacuum hκ hα hm hN.le z
  obtain ⟨D,hD,hd⟩ := uniform_jets hκ hα hm hN.le z
  refine ⟨A+B+D, by positivity, N*4+26, ?_⟩
  intro E R hR r j a had t ht
  have hp := zero_lt_one.trans_le hR
  have hr : 1 ≤ (r : ℝ)⁻¹ := (one_le_inv₀ r.property.1).mpr r.property.2.le
  have hu := (ha E R hR j).2 r
  have hv := mul_le_mul_of_nonneg_left ((hb E R hR).2 r)
    (show 0 ≤ ((2*π*R)^4)⁻¹ by positivity)
  rw [inv_mul_cancel_left₀ (by positivity)] at hv
  have ht' : t ∈ window := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hk := good_derivative (hd R hR r) ht' a had
  have hv' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr
    (show N + 8 ≤ N * 4 + 26 by omega)) hB
  have hk' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr
    (show N + N ≤ N * 4 + 26 by omega)) hD
  exact (add_le_add (add_le_add hu (hv.trans hv')) (hk.trans hk')).trans (by linarith)

end UV.MarkedRay
