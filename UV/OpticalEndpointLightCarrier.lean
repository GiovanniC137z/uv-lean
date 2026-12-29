import UV.OpticalEndpointLightSlot
import UV.OpticalEndpointLightRealize

/-! The graph gives the exact closed magnetic oscillator form, including every other mode through its form embedding. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def Wave (E:ℝ) (x:M.D):Prop:=∀ y:M.D,M.q y x=(E:ℂ)*⟪M.base y,M.base x⟫
def Bottom (μ:ℝ):Prop:=1≤μ ∧ ∀ x:M.D,μ*‖M.base x‖^2≤‖M.into x‖^2
open Resolution
variable [CompleteSpace V] [CompleteSpace Z]
theorem exists_form:Nonempty (Realized M.base M.q):=
  realize (T:=Tri V Z) M.into M.base_one M.total_base (fun _ _=>rfl)
    M.bound_full M.closed_range M.strong_subseq

def full:Realized M.base M.q:=M.exists_form.some

end Mode

end UV.RadialLight
