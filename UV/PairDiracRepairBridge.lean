import UV.PairDiracRepairRemoval
import UV.PairDiracRepairWaves

/-! Resolve the distinguished full-minus-empty kernel before a contact, including a time on the diagonal. The right side is an ordinary mixed-slot product with one additional elementary charged segment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {T t s : ℝ}

def through (i j : Slot) (V : Spin) : Spin →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => (A*V) i j
       map_add' := fun A B => by rw [add_mul]; rfl
       map_smul' := fun z A => by rw [smul_mul_assoc]; rfl } : Spin →ₗ[ℂ] ℂ)

theorem cut_int (p : Fibre) (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    Integrable (fun u => green (empty p) T t u * mixing p * green p T u s)
      (spanTime T) := by
  have hi := (resolvent_identity (empty p) p ht hs).1
  have hh : generator (empty p) - generator p = -mixing p := by
    rw [unperturbed,generator_split]; abel
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ht.1.trans ht.2)] at hi
  have he : (fun u => green (empty p) T t u * mixing p * green p T u s) =
      -insertion (empty p) p T t s := by
    funext u
    rw [Pi.neg_apply,insertion,hh,mul_neg,neg_mul,neg_neg]
  rw [he]
  exact hi.neg

theorem difference_entry (p : Fibre) (ht : t∈Icc 0 T) (hs : s∈Icc 0 T)
    (V : Spin) (i j : Slot) :
    ((before p T t s - before (empty p) T t s)*V) i j =
      -(∫ u, ∑ k : Slot, (green (empty p) T t u * mixing p) i k *
        (green p T u s * V) k j ∂spanTime T) := by
  have h := congrArg (through i j V) (before_difference p ht hs)
  rw [map_neg,intervalIntegral.integral_of_le (ht.1.trans ht.2),
    ←(through i j V).integral_comp_comm (cut_int p ht hs)] at h
  refine h.trans ?_
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards with u
  change (green (empty p) T t u * mixing p * green p T u s * V) i j = _
  rw [mul_assoc _ (green p T u s) V,Matrix.mul_apply]

end UV.FixedShell
