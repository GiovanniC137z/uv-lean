import UV.PairDiracRepairPorts

/-! The full cyclic Cauchy–Schwarz bound for every length at least two. Each edge retains both its incoming and outgoing angular frequency. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable {T : ℝ} (ht : 0≤T)

theorem mass_meas (T : ℝ) (n : ℕ) (A : Circuit) {X : Type*} [MeasurableSpace X]
    (u v : X → ℝ) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => chainMass T n A (u x) (v x)) :=
  (chain_meas T n A _ _ _ (hu.comp measurable_fst) (hv.comp measurable_fst)
    measurable_snd).norm.stronglyMeasurable.integral_prod_right'.measurable

include ht
theorem chain_estimate (n : ℕ) (A : Circuit) (u v : ℝ) :
    Integrable (chain T (n+1) A u v) ∧
    chainMass T (n+1) A u v ≤ rowSize T (A 0) u * (interior T n A * colSize T (A (n+1)) v) := by
  induction n generalizing A u with
  | zero =>
    haveI : IsProbabilityMeasure (volume : Measure (Wires 0)) := ⟨empty_mass⟩
    have h := paid_mul (paid_row ht (A 0) u) (paid_col ht (A 1) v)
    refine norm_step T 0 A u v (fun _ => integrable_const _) _ ?_ ?_
    · simpa only [chainMass,chain,rest,integral_const,measureReal_def,empty_mass,ENNReal.toReal_one,one_smul] using h.1
    · simpa only [chainMass,chain,rest,integral_const,measureReal_def,empty_mass,ENNReal.toReal_one,one_smul,
        interior,one_mul] using h.2
  | succ n ih =>
    let D := interior T n (rest A)*colSize T (A (n+1+1)) v
    have hd : 0≤D := mul_nonneg (interior_nonneg ht _ _) (sqrt_nonneg _)
    have h := paid_mul (paid_row ht (A 0) u) (row_paid ht (A 1))
    have hm := h.1.mul_const D
    have hb (x : ℝ) : ‖port T (A 0) u x‖ * chainMass T (n+1) (rest A) x v ≤
        ‖port T (A 0) u x‖ * rowSize T (A 1) x * D := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (rest A) x).2 (norm_nonneg _)
    have hi : Integrable (fun x => ‖port T (A 0) u x‖ * chainMass T (n+1) (rest A) x v) := by
      refine hm.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact ((((port_meas T (A 0)).comp (measurable_const.prodMk measurable_id)).norm).mul
          (mass_meas T _ _ id (fun _ => v) measurable_id measurable_const)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (show 0 ≤ chainMass T _ _ _ _ from integral_nonneg fun _ => norm_nonneg _))]
        exact hb x
    refine norm_step T _ A u v (fun x => (ih (rest A) x).1) _ hi
      ((integral_mono hi hm hb).trans ?_)
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right h.2 hd).trans_eq ?_
    rw [interior]
    unfold D
    ring

def loopCost (T : ℝ) (n : ℕ) (A : Circuit) :=
  portCost T (A 0) * (interior T n A * portCost T (A (n+1)))

def loopPort (T : ℝ) (n : ℕ) (A : Circuit) (z : ℝ × Wires (n+1)) :=
  chain T (n+1) A z.1 z.1 z.2

theorem cycle_estimate (n : ℕ) (A : Circuit) :
    Integrable (loopPort T n A) ∧ (∫ z, ‖loopPort T n A z‖) ≤ loopCost T n A := by
  have h := paid_mul (row_paid ht (A 0)) (col_paid ht (A (n+1)))
  have hd := interior_nonneg ht n A
  have hf := h.1.mul_const (interior T n A)
  have hb (x : ℝ) : chainMass T (n+1) A x x ≤
      rowSize T (A 0) x * colSize T (A (n+1)) x * interior T n A := by
    exact (chain_estimate ht n A x x).2.trans_eq (by ring)
  have hi : Integrable (fun x => chainMass T (n+1) A x x) := by
    refine hf.mono' (mass_meas T _ _ id id measurable_id measurable_id).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ chainMass T _ _ _ _ from integral_nonneg fun _ => norm_nonneg _)]
    exact hb x
  have hm : Measurable (loopPort T n A) :=
    chain_meas T _ A _ _ _ measurable_fst measurable_fst measurable_snd
  have hj : Integrable (loopPort T n A) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (chain_estimate ht n A x x).1,hi⟩
  refine ⟨hj,?_⟩
  change (∫ z,‖loopPort T n A z‖ ∂volume.prod volume) ≤ _
  rw [integral_prod _ hj.norm]
  refine (integral_mono hi hf hb).trans ?_
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right h.2 hd).trans_eq ?_
  unfold loopCost
  ring

end UV.FixedShell
