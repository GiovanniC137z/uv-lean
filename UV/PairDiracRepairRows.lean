import UV.PairDiracRepairSquare

/-! The Fourier edge is Hilbert–Schmidt. Its rows and columns have finite square mass at every frequency, with an integrable total on the continuous plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

def portCost (T : ℝ) (A : Edge) := 2*π*(A.bound*T)

theorem portCost_nonneg {T : ℝ} (ht : 0≤T) (A : Edge) : 0 ≤ portCost T A := by
  have h := A.nonneg
  unfold portCost
  positivity

theorem port_hs {T : ℝ} (ht : 0≤T) (A : Edge) :
    Integrable (fun z : ℝ × ℝ => ‖port T A z.1 z.2‖^2) (volume.prod volume) ∧
    (∫ z : ℝ × ℝ, ‖port T A z.1 z.2‖^2 ∂volume.prod volume) ≤ portCost T A ^ 2 := by
  obtain ⟨hi,he⟩ := head_hs ht A
  have hg := hi.integral_prod_right.const_mul (2*π)
  have hb := row_fubini volume volume (fun v u => ‖port T A u v‖^2)
    (fun v => 2*π * (∫ x, ‖tailWave T A v x‖^2 ∂spanTime T))
    (((port_meas T A).comp measurable_swap).norm.pow_const 2)
    (fun _ _ => sq_nonneg _) hg (port_sq T ht A)
  refine ⟨hb.1.swap,?_⟩
  rw [←integral_prod_swap]
  refine hb.2.le.trans ?_
  dsimp only
  rw [integral_const_mul]
  have eq := (integral_prod_symm _ hi).symm.trans he
  refine (mul_le_mul_of_nonneg_left eq.le (show 0≤2*π by positivity)).trans ?_
  have hp : 0 ≤ 2*π := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (time_sq ht A).2 hp) hp).trans_eq ?_
  unfold portCost
  ring

def rowSize (T : ℝ) (A : Edge) (u : ℝ) := sqrt (∫ v, ‖port T A u v‖^2)
def colSize (T : ℝ) (A : Edge) (v : ℝ) := sqrt (∫ u, ‖port T A u v‖^2)

theorem row_meas (T : ℝ) (A : Edge) : Measurable (rowSize T A) :=
  ((port_meas T A).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.sqrt

theorem col_meas (T : ℝ) (A : Edge) : Measurable (colSize T A) :=
  (((port_meas T A).comp measurable_swap).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.sqrt

def Paid (f : ℝ → ℝ) (B : ℝ) := Measurable f ∧ (∀ x,0≤f x) ∧
  Integrable (fun x => f x^2) ∧ sqrt (∫ x, f x^2) ≤ B

theorem row_paid {T : ℝ} (ht : 0≤T) (A : Edge) : Paid (rowSize T A) (portCost T A) := by
  obtain ⟨hi,he⟩ := port_hs ht A
  refine ⟨row_meas T A,fun _ => sqrt_nonneg _,?_⟩
  have hu (u) : rowSize T A u ^2 = ∫ v, ‖port T A u v‖^2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [hu]
  rw [←integral_prod _ hi]
  exact ⟨hi.integral_prod_left,sqrt_le_iff.mpr ⟨portCost_nonneg ht _,he⟩⟩

theorem col_paid {T : ℝ} (ht : 0≤T) (A : Edge) : Paid (colSize T A) (portCost T A) := by
  obtain ⟨hi,he⟩ := port_hs ht A
  refine ⟨col_meas T A,fun _ => sqrt_nonneg _,?_⟩
  have hu (v) : colSize T A v ^2 = ∫ u, ‖port T A u v‖^2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [hu]
  rw [←integral_prod_symm _ hi]
  exact ⟨hi.integral_prod_right,sqrt_le_iff.mpr ⟨portCost_nonneg ht _,he⟩⟩

end UV.FixedShell
