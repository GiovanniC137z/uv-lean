import UV.OpticalEndpointLightObservables

/-! The constant coercivity shift disappears from the normalized evolution. In particular this is the ground state selected by the manuscript's vacuum-referenced Hamiltonian. -/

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

open Transfer Resolution.Realized
variable {μ:ℝ} (f:M.Bottom μ)
include f
theorem level_above (i:M.Modes):0≤M.freq μ i:=by
  have l:=f.2 (M.state i)
  rw [←M.row_norm,M.eigen i (M.state i),M.basis_val,Complex.re_ofReal_mul,
    ←RCLike.re_eq_complex_re,←norm_sq_eq_re_inner,M.basis.orthonormal.1,one_pow,
    mul_one,mul_one] at l
  exact sub_nonneg.mpr l

theorem shift_flow (v:Ladder Z) (t:ℝ):
    flow M.basis v (M.freq 1) t=(exp (-|t| *(μ-1)):ℂ) • flow M.basis v (M.freq μ) t:=by
  apply M.basis.repr.injective
  refine lp.ext <| funext fun i=>?_
  have l:=M.level_above f i
  have a:0≤M.freq 1 i:=by unfold freq at *;linarith only [l,f.1]
  rw [M.basis.repr_apply_apply,M.basis.repr_apply_apply,flow_at,inner_smul_right,flow_at,damping,
    damping,max_eq_right a,max_eq_right l,←mul_assoc,←Complex.ofReal_mul,←exp_add]
  unfold freq
  ring_nf

omit f in
theorem original {u:Z} {x:M.D} (s:M.Selected u μ x):
    Tendsto (fun t=>prepared (flow M.basis (one 0 u) (M.freq 1) t)) atTop (𝓝 (M.base x)):=by
  apply s.2.2.2.congr'
  refine .of_forall fun t=>?_
  dsimp only
  rw [M.shift_flow s.1,prepared,prepared,norm_smul,Complex.norm_real,Real.norm_of_nonneg
    (exp_pos _).le,smul_smul,←Complex.ofReal_mul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (exp_pos _).ne',mul_one]

end Mode

end UV.RadialLight
