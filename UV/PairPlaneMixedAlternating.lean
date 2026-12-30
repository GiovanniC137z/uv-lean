import UV.PairPlaneMixedDifference
import UV.PairPlaneMixedSwitch

/-! The alternating sum of constant-subtracted source modes is exactly the potential finite difference times the unswitched spin trace. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def starting (q : Wave n) (v : Word j n) (z : Split j) (k : Momentum) : Row j :=
  fun l => k + base q v z l

theorem alternating (a : Axes n) (q : Wave n) {v : Word j n} (hv : multilinear v)
    (z : Split j) (k : Momentum) (f : Row j → ℝ) :
    (∑ y : Split n, (parity y : ℂ) * (spinTrace a (toggle q y) v z *
      (f (fun l => k + route (toggle q y) v l) : ℂ))) =
    spinTrace a q v z * (difference f (starting q v z k) (dir q v z) : ℂ) := by
  rw [← (switches hv z).symm.sum_comp,Fintype.sum_prod_type,difference,
    Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single_of_mem (fun _ => true) (Finset.mem_univ _)]
  · let y := (switches hv z).symm (b,fun _ => true)
    have hs : ∀ i, y (sLabel v z i) = true := switches_right hv z b (fun _ => true)
    have hb : (fun i => y (proj v z i)) = b := funext (switches_left hv z b _)
    have hp : (fun l => k + route (toggle q y) v l) =
        corner (starting q v z k) (dir q v z) b := by
      rw [switches_route _ _ _ _ hs,hb]
      ext1 l
      simp only [corner,Pi.add_apply,starting,add_assoc]
    rw [switch_trace,if_pos hs,switches_parity hv z y hs,hb,hp,Complex.ofReal_mul]
    ring
  · intro s _ h
    have hn : ¬ ∀ i, (switches hv z).symm (b,s) (sLabel v z i) = true := by
      simp only [switches_right]
      exact fun he => h (funext he)
    rw [switch_trace,if_neg hn,zero_mul,mul_zero]

end UV.PairPlane.Rooted
