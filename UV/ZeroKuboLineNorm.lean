import UV.ZeroKuboMoves

/-! The real sampled line after subtracting the field at its root. The displacement to the beginning of the link can be any periodic representative. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R : ℝ} {hr : 0<R} {b : Frame} {U : ℝ}

def slope (B : V → V) (o d z y : V) (t : ℝ) := ⟪z,diff B (y+o) (d+t • z)⟫
def residual (B : V → V) (o d z y : V) := ∫ t,slope B o d z y t ∂segmentLaw

theorem slope_cont (F : Connection b) (o d z : V) :
    Continuous (Function.uncurry (slope F.A o d z)) := by
  have h := F.ha
  unfold Function.uncurry slope diff
  fun_prop

theorem slope_bound (F : Connection b) (o d z y : V) (t : ℝ) :
    |slope F.A o d z y t| ≤ ‖z‖*(2*F.M) :=
  (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (diff_bound F _ _) (norm_nonneg _))

theorem short_step (d z : V) {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    ‖d+t • z‖≤‖d‖+‖z‖ := by
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)

variable {B : Connection (frame hr)} (hB : Controlled B U)
include hB
theorem slope_price (o d z : V) {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    (∫ y,slope B.A o d z y t^2 ∂cellVolume (frame hr)) ≤
      ‖z‖^2*((‖d‖+‖z‖)^2*U) := by
  have hi : Integrable (fun y => slope B.A o d z y t^2) (cellVolume (frame hr)) := by
    have hc : Continuous (fun y => slope B.A o d z y t) :=
      (slope_cont B o d z).comp (continuous_id.prodMk continuous_const)
    apply bounded_int _ (hc.pow 2).aestronglyMeasurable (B:=(‖z‖*(2*B.M))^2)
    intro y
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (slope_bound ..) _
  apply le_trans _ (mul_le_mul_of_nonneg_left ((control_diff hB o (d+t • z)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (short_step d z ht) 2)
      hB.nonneg)) (sq_nonneg ‖z‖))
  rw [←integral_const_mul]
  apply integral_mono hi ((diff_int B o (d+t • z)).const_mul _)
  intro y
  dsimp only
  rw [←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) _

theorem residual_price (o d z : V) :
    Integrable (fun y => residual B.A o d z y^2) (cellVolume (frame hr)) ∧
    (∫ y,residual B.A o d z y^2 ∂cellVolume (frame hr)) ≤ ‖z‖^2*((‖d‖+‖z‖)^2*U) :=
  segment_bound _ _ (slope_cont B o d z).measurable (slope_bound B o d z)
    (fun _ ht => slope_price hB o d z ht)

end UV.SlabPhoton.Periodic
