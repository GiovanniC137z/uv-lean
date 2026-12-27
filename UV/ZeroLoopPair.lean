import Mathlib.Analysis.Normed.Ring.InfiniteSum
import UV.ZeroPhotonGrid
import UV.ZeroRayLattice

/-! An independent photon and charged loop on the same growing torus.
The proof gives absolute summability in both variables at once, retains
the harmonic zero-mode convention and uses a single depth in both sums. -/

noncomputable section
open MeasureTheory Real UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
namespace UV.MarkedRay

set_option maxHeartbeats 950000

abbrev Kernel := Depth → OSFourSpace → OSFourSpace → ℝ

def loopTerm (d : ℝ) (F : Kernel) (r : Depth) (q : TorusMode × TorusMode) : ℝ :=
  photon r (boxMomentum d q.1) * F r (boxMomentum d q.1) (boxMomentum d q.2)

def loopDensity (d : ℝ) (F : Kernel) (r : Depth) : ℝ :=
  (∑' q, loopTerm d F r q) / (2 * π / d) ^ 4 / (2 * π / d) ^ 4

def estimate (C : ℝ) (a n : ℕ) (F : Kernel) : Prop :=
  ∀ (r : Depth) (p k : OSFourSpace), |F r p k| ≤
    C * ((r : ℝ)⁻¹) ^ a * (1 + ‖p‖) ^ n * normalPacketWeight k

/-- The denominator has one factor of the volume for each free sum. -/
theorem double_sum {C : ℝ} (hC : 0 ≤ C) (a n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F : Kernel, estimate C a n F →
      ∀ r : Depth, Summable (fun q => ‖loopTerm d F r q‖) ∧
        (∑' q, ‖loopTerm d F r q‖) / (2 * π / d) ^ 4 / (2 * π / d) ^ 4 ≤
          B * ((r : ℝ)⁻¹) ^ (a + (n + 2)) := by
  obtain ⟨U,hU,HU⟩ := photon_moment_per_volume n
  obtain ⟨V,hV,HV⟩ := packet_per_volume
  refine ⟨C * U * V, by positivity, ?_⟩
  intro d hd hd1 F hF r
  have hr := r.property.1
  obtain ⟨hP,bP⟩ := HU d hd hd1 r hr r.property.2.le
  obtain ⟨hW,bW⟩ := HV d hd hd1
  let P := fun i => (1 + ‖boxMomentum d i‖) ^ n * photon r (boxMomentum d i)
  let W := fun i => normalPacketWeight (boxMomentum d i)
  let D := C * ((r : ℝ)⁻¹) ^ a
  let T := (2 * π / d) ^ 4
  have hT : 0 < T := by unfold T; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hp (i) : 0 ≤ P i := by unfold P photon; positivity
  have hw (i) : 0 ≤ W i := by unfold W normalPacketWeight; positivity
  have major (q : TorusMode × TorusMode) : ‖loopTerm d F r q‖ ≤ D * (P q.1 * W q.2) := by
    have hn : 0 ≤ photon r (boxMomentum d q.1) := by unfold photon; positivity
    rw [loopTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (hF r _ _) hn).trans_eq (by unfold D P W; ring)
  have H : HasSum (fun q : TorusMode × TorusMode => P q.1 * W q.2)
      ((∑' i, P i) * (∑' i, W i)) :=
    hP.hasSum.mul hW.hasSum (hP.mul_of_nonneg hW hp hw)
  have hi := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) major (H.mul_left D).summable
  refine ⟨hi, ?_⟩
  have hsum := hi.tsum_le_tsum major (H.mul_left D).summable
  rw [(H.mul_left D).tsum_eq] at hsum
  have hW0 : 0 ≤ (∑' i, W i) / T := div_nonneg (tsum_nonneg hw) hT.le
  calc
    _ ≤ D * ((∑' i, P i) * (∑' i, W i)) / T / T :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum hT.le) hT.le
    _ = D * (((∑' i, P i) / T) * ((∑' i, W i) / T)) := by ring
    _ ≤ D * ((U * ((r : ℝ)⁻¹) ^ (n + 2)) * V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul bP bW hW0 (by positivity)) hD
    _ = _ := by unfold D; rw [pow_add _ a (n + 2)]; ring

theorem density_control {C : ℝ} (hC : 0 ≤ C) (a n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F : Kernel, estimate C a n F →
      (∀ p k, Measurable (fun r => F r p k)) →
      Measurable (loopDensity d F) ∧
      ∀ r : Depth, |loopDensity d F r| ≤ B * ((r : ℝ)⁻¹) ^ (a + (n + 2)) := by
  obtain ⟨B,hB,H⟩ := double_sum hC a n
  refine ⟨B,hB,?_⟩
  intro d hd hd1 F hb hm
  have hs := H d hd hd1 F hb
  constructor
  · have he (q) : Measurable (fun r => loopTerm d F r q) := by
      unfold loopTerm
      exact (by unfold photon; fun_prop :
        Measurable (fun r : Depth => photon r (boxMomentum d q.1))).mul (hm _ _)
    exact ((measurable_sum_depth (f := loopTerm d F) he
      (fun r => (hs r).1.of_norm)).div_const _).div_const _
  · intro r
    have hT : 0 < (2 * π / d) ^ 4 := by positivity
    rw [loopDensity, abs_div, abs_div, abs_of_pos hT, ← Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (norm_tsum_le_tsum_norm (hs r).1) hT.le) hT.le).trans
        (hs r).2

end UV.MarkedRay
