import UV.PairDiracRepairCycle
import UV.PairDiracRepairTrace

/-! The absolutely integrable multi-frequency expression gives the physical closed operator trace after inserting one factor (2π)⁻¹ per independent angular frequency. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

def sewAll (T : ℝ) : ℕ → Circuit → Edge
  | 0,A => A 0
  | n+1,A => combine T (A 0) (sewAll T n (rest A))

variable {T : ℝ}

theorem fold_carrier (ht : 0≤T) (n : ℕ) (A : Circuit) (u v : ℝ) :
    (∫ w,chain T (n+1) A u v w) =
    ∫ x,port T (A 0) u x * (∫ w,chain T n (rest A) x v w) := by
  let f : ℝ × Wires n → ℂ := fun z =>
    port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2
  have h : Integrable f (volume.prod volume) :=
    ((wire_law n).integrable_comp_emb (cutWires n).measurableEmbedding).mp
      (chain_estimate ht n A u v).1
  change (∫ z,f (cutWires n z))=_
  rw [(wire_law n).integral_comp' _]
  change (∫ z,f z ∂volume.prod volume) = _
  rw [integral_prod _ h]
  simp only [f,integral_const_mul]

theorem carrier_path (ht : 0<T) (n : ℕ) (A : Circuit) (u v : ℝ) :
    (∫ w,chain T n A u v w) =
      ((2*π:ℝ):ℂ)^n * port T (sewAll T n A) u v := by
  induction n generalizing A u with
  | zero =>
    simp only [chain,integral_const,measureReal_def,empty_mass,ENNReal.toReal_one,
      one_smul,pow_zero,one_mul,sewAll]
  | succ n ih =>
    rw [fold_carrier ht.le]
    simp_rw [ih,mul_left_comm (port T (A 0) _ _) (((2*π:ℝ):ℂ)^n)]
    rw [integral_const_mul,port_seam T _ _ ht,pow_succ,sewAll,mul_assoc]

theorem carrier_closed (ht : 0<T) (n : ℕ) (A : Circuit) :
    (∫ z,loopPort T n A z) =
      ((2*π:ℝ):ℂ)^(n+2) * diag T (sewAll T (n+1) A) := by
  change (∫ z,loopPort T n A z ∂volume.prod volume) = _
  rw [integral_prod _ (cycle_estimate ht.le n A).1]
  change (∫ u,∫ w,chain T (n+1) A u u w) = _
  simp_rw [carrier_path ht,sewAll]
  rw [integral_const_mul,port_trace _ _ ht,pow_succ _ (n+1),mul_assoc]

theorem trace_sewn (T : ℝ) (n : ℕ) (A : Circuit) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (spanTime T))) :
    HasSum (fun i => inner ℂ (b i) (SlabKernel.operator (spanTime T)
        (sewAll T (n+1) A) (b i))) (diag T (sewAll T (n+1) A)) := by
  rw [sewAll,←cyclic_two]
  have h := SlabKernel.trace_pair (spanTime T) b (A 0) (sewAll T n (rest A))
  simp only [combine,sew_operator]
  exact h

end UV.FixedShell
