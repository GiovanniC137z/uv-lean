import UV.PairDiracRepairGlue
import UV.PairDiracRepairRows

/-! Trace identity with Lebesgue angular frequency. Two Hilbert–Schmidt time kernels suffice, even when the position kernels have jumps along the time diagonal. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable {T : ℝ} (A B : Edge)

theorem head_tail (T u x : ℝ) :
    headWave T A u x = conj (tailWave T (transposeConj A) u x) := by
  rw [headWave,tailWave,←integral_conj]
  simp only [transposeConj,map_mul,RCLike.conj_conj,opening_fourier_wave_conj,neg_neg]

theorem tail_L2 (ht : 0≤T) :
    MemLp (fun z : ℝ × ℝ => tailWave T A z.2 z.1) 2 ((spanTime T).prod volume) :=
  (memLp_two_iff_integrable_sq_norm
    ((tail_meas T A).comp measurable_swap).aestronglyMeasurable).mpr (head_hs ht A).1

theorem head_L2 (ht : 0≤T) :
    MemLp (fun z : ℝ × ℝ => headWave T A z.2 z.1) 2 ((spanTime T).prod volume) := by
  refine (memLp_two_iff_integrable_sq_norm
    ((head_meas T A).comp measurable_swap).aestronglyMeasurable).mpr ?_
  change Integrable (fun z : ℝ × ℝ => ‖headWave T A z.2 z.1‖^2) _
  simp only [head_tail,RCLike.norm_conj]
  exact (head_hs ht (transposeConj A)).1

theorem time_product (ht : 0<T) (x : ℝ) :
    (∫ u,headWave T A u x * tailWave T B u x) =
    ((2*π:ℝ):ℂ) * (combine T B A).val x x := by
  simp_rw [mul_comm (headWave T A _ x)]
  exact (wave_product ht (B.val x) (fun y => A.val y x)
    (B.measurable.comp (measurable_const.prodMk measurable_id))
    (A.measurable.comp (measurable_id.prodMk measurable_const))
    _ _ (B.bounded x) (fun y => A.bounded y x)).2

def diag (T : ℝ) (C : Edge) := ∫ x,C.val x x ∂spanTime T

theorem cyclic_two (T : ℝ) :
    diag T (combine T B A) = diag T (combine T A B) := by
  unfold diag combine
  simp only [sew]
  rw [time_swap T (f := fun x y => B.val x y * A.val y x)
    (B.measurable.mul (A.measurable.comp measurable_swap)) (B.bound*A.bound)
    (fun x y => (norm_mul_le _ _).trans
      (mul_le_mul (B.bounded x y) (A.bounded y x) (norm_nonneg _) B.nonneg))]
  simp only [mul_comm (B.val _ _)]

theorem port_trace (ht : 0<T) :
    (∫ u,port T (combine T A B) u u) = ((2*π:ℝ):ℂ) * diag T (combine T A B) := by
  have h := (head_L2 A ht.le).integrable_mul (tail_L2 B ht.le)
  simp_rw [sew_port T A B ht.le]
  rw [integral_integral_swap (f := fun u x => headWave T A u x * tailWave T B u x) h.swap]
  simp_rw [time_product A B ht]
  rw [integral_const_mul,←cyclic_two A B]
  rfl

end UV.FixedShell
