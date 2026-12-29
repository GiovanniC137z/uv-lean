import UV.OpticalEndpointLightJacobi

/-! Absolutely summable diagonal and exchange terms in the selected oscillator. Cross terms retain the full multiplication operator of the other variables. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def diag (x:M.D) (n:ℕ):=‖x.val n‖^2+M.k*((n:ℝ)*‖M.base x n‖^2)+
  (2*(n:ℝ)+1)*‖M.F x n‖^2
def term (x:M.D) (n:ℕ):=M.diag x n-2*M.cross x n
theorem number (x:M.D):HasSum (fun n:ℕ=>(n:ℝ)*‖M.base x n‖^2) (‖M.lower x‖^2):=by
  rw [(squares (M.lower x)).unique (M.dec_sq x)]
  exact (M.occupation x).hasSum
theorem diagonal (x:M.D):HasSum (M.diag x)
    (‖x.val‖^2+M.k*‖M.lower x‖^2+(‖M.up x‖^2+‖M.dn x‖^2)):=by
  refine (((squares x.val).add ((M.number x).mul_left M.k)).add ((M.up_sum x).add
    (M.dn_sum x))).congr_fun fun i=>?_
  unfold diag
  ring
theorem accounting (x:M.D):HasSum (M.term x) (‖M.into x‖^2):=by
  have t:=(M.diagonal x).sub ((M.cross_sum x).mul_left 2)
  rw [M.square,M.diff,norm_sub_sq (𝕜:=ℂ)]
  convert t using 1
  change _+(_-2*⟪M.up x,M.dn x⟫.re+_)=_
  ring
theorem cross_cost (x:M.D) (i:ℕ):|⟪M.F x i,M.F x (i+2)⟫.re|≤
    ‖M.F x i‖*‖M.F x (i+2)‖:=(Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)

end Mode

end UV.RadialLight
