import UV.OpticalEndpointLightLong
import UV.OpticalEndpointLightOverlap
import UV.OpticalEndpointLightShell

/-! Long-slab selection for the coupled oscillator starting in the product of the chosen-mode vacuum and the ground vector of the free remaining modes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)
variable [CompleteSpace V] [CompleteSpace Z]
open Resolution

open Resolution.Realized Transfer
def Selected (u:Z) (μ:ℝ) (x:M.D):Prop:=
  M.Bottom μ ∧ ‖M.base x‖=1 ∧ M.Wave μ x ∧
  Tendsto (fun t=>prepared (flow M.basis (one 0 u) (M.freq μ) t)) atTop (𝓝 (M.base x))

theorem selected {u:Z} (q:‖u‖=1) (B:M.Cone u):∃ μ x,M.Selected u μ x:=by
  letI:Nontrivial (Ladder Z):=⟨one 0 u,0,fun h=>by
    have e:u=0:=(lp.single_apply_self 2 (0:ℕ) u (E:=fun _:ℕ=>Z)).symm.trans
      (congrArg (fun x:Ladder Z=>x 0) h)
    rw [e,norm_zero] at q;exact zero_ne_one q⟩
  obtain ⟨μ,m,b,x,k,a⟩:=M.full.normalized
  have f:M.Bottom μ:=⟨m,fun y=>(b _).trans_eq (M.row_norm y)⟩
  obtain ⟨z,o,w⟩:=M.overlap B f k ((M.row_norm x).symm.trans a)
  obtain ⟨v,n,s,d⟩:=M.full.select m b o (one 0 u) w
  exact ⟨μ,v,f,n,s,d⟩

end Mode

end UV.RadialLight
