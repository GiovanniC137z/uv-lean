import UV.PairDiracRepairCertificates
import UV.PairDiracRepairOpen

/-! The additional spatially summable mixing in the resolvent difference is the actual unmarked pair at the translated reciprocal mode. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {T : ℝ} (M : Model)

structure Offset (X : Type) [MeasurableSpace X] where
  move : X → Site
  meas : Measurable move

def bare (b : Offset X) (x : X) (j : Site) (_ : ℝ) := mixing (atSite M (j+b.move x))

def bareVertex (T : ℝ) (b : Offset X) : Vertex X T where
  val := bare M b
  mass x j := ‖mixing (atSite M (j+b.move x))‖
  nonneg _ _ := norm_nonneg _
  bound _ _ _ _ := le_rfl
  meas j := (measurable_of_countable (fun k => mixing (atSite M (j+k)))).comp
    (b.meas.comp measurable_fst)

def bareCost := ∑' j,‖mixing (atSite M j)‖

theorem bare_sum (b : Offset X) :
    SummedSite (bareVertex M T b) (fun _ => bareCost M) := by
  intro x
  refine ⟨(mix_sum M).comp_injective (Equiv.addRight (b.move x)).injective,?_⟩
  exact ((Equiv.addRight (b.move x)).tsum_eq (fun k => ‖mixing (atSite M k)‖)).le

theorem bare_entry (b : Offset X) (x : X) (j : Site) (s : ℝ) :
    (bareVertex M T b).val x j s = mixing (atSite M (j+b.move x)) := rfl

end UV.FixedShell
