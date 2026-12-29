import UV.OpticalEndpointLightForm

/-! The square of the real magnetic coordinate in the phase-rotated Hermite basis. Its cross term connects exactly levels n and n + 2. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def F (x:M.D) (i:ℕ):=M.field (M.base x i)
def up (x:M.D):=liftOp M.field (M.raise x)
def dn (x:M.D):=liftOp M.field (M.lower x)
theorem up_at (x:M.D) (i:ℕ):M.up x i=inc (M.F x) i:=by
  change M.field ((amp i:ℂ) • M.base x (i-1))=_
  exact map_smul ..
theorem dn_at (x:M.D) (i:ℕ):M.dn x i=dec (M.F x) i:=by
  change M.field ((amp (i+1):ℂ) • M.base x (i+1))=_
  exact map_smul ..
theorem diff (x:M.D):M.mark x=M.up x-M.dn x:=map_sub (liftOp M.field) _ _
theorem up_sum (x:M.D):HasSum (fun n:ℕ=>((n:ℝ)+1)*‖M.F x n‖^2) (‖M.up x‖^2):=by
  have h:=(hasSum_nat_add_iff' 1).mpr (squares (M.up x))
  simpa only [up_at,Finset.range_one,Finset.sum_singleton,Nat.cast_zero,zero_mul,sub_zero,inc,amp_size,Nat.add_sub_cancel,Nat.cast_add,
    Nat.cast_one] using h
theorem dn_sum (x:M.D):HasSum (fun n:ℕ=>(n:ℝ)*‖M.F x n‖^2) (‖M.dn x‖^2):=by
  rw [←hasSum_nat_add_iff' 1]
  simpa only [dn_at,dec,amp_size,Finset.range_one,Finset.sum_singleton,Nat.cast_zero,
    zero_mul,sub_zero] using squares (M.dn x)
def link (n:ℕ):=amp (n+1)*amp (n+2)
def cross (x:M.D) (n:ℕ):=link n*⟪M.F x n,M.F x (n+2)⟫.re
theorem cross_sum (x:M.D):HasSum (M.cross x) ⟪M.up x,M.dn x⟫.re:=by
  have s:=(hasSum_nat_add_iff' 1).mpr
    (Complex.reCLM.hasSum (lp.hasSum_inner (𝕜:=ℂ) (M.up x) (M.dn x)))
  simp only [Finset.range_one,Finset.sum_singleton,Complex.reCLM_apply,M.up_at,
    inc_zero,inner_zero_left,Complex.zero_re,sub_zero] at s
  refine s.congr_fun fun i=>?_
  rw [M.dn_at,inc,dec,Nat.add_sub_cancel,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,cross,link,mul_assoc]

end Mode

end UV.RadialLight
