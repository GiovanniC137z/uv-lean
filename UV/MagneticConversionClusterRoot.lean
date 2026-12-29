import UV.ContinueMarkedPhotonGaussian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing

/-! A square-root coupling bound that includes coinciding samples. The proof never inverts the covariance. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]


abbrev Cov (ι:Type) := Matrix ι ι ℝ

theorem root_positive (A:Cov ι):(CFC.sqrt A).PosSemidef:=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem root_squared {A:Cov ι} (h:A.PosSemidef):
    CFC.sqrt A*CFC.sqrt A=A:=CFC.sqrt_mul_sqrt_self A h.nonneg

theorem trace_pair_nonneg {A B:Cov ι} (a:A.PosSemidef) (b:B.PosSemidef):
    0≤trace (A*B):=by
  have h:=a.mul_mul_conjTranspose_same (CFC.sqrt B)
  rw [(root_positive B).1.eq] at h
  conv_rhs => rw [←root_squared b,trace_mul_cycle' A,←mul_assoc]
  exact h.trace_nonneg

omit [DecidableEq ι] in
theorem sum_squares (A:Cov ι):trace (Aᴴ*A)=∑ i, ∑ j, (A j i)^2:=by
  simp [Matrix.trace,Matrix.diag_apply,mul_apply,pow_two]

theorem hilbert_schmidt {R S:Cov ι} (r:R.PosSemidef) (s:S.PosSemidef):
    let D:=R-S
    trace ((D*D)ᴴ*(D*D))≤2*trace ((R*R-S*S)ᴴ*(R*R-S*S)):=by
  intro D
  have h:Dᴴ=D:=by simp only [D,conjTranspose_sub,r.1.eq,s.1.eq]
  have e:D*D=R*D-S*D:=by unfold D; noncomm_ring
  have f:R*R-S*S=R*D+D*S:=by unfold D; noncomm_ring
  have pos {U V:Cov ι} (a:U.PosSemidef) (b:V.PosSemidef):
      0≤trace (D*U*(D*V)):=by
    rw [←mul_assoc,←h]
    have q:=a.mul_mul_conjTranspose_same D
    rw [h] at q
    rw [h]
    exact trace_pair_nonneg q b
  have q:=pos r s
  have t:=pos s r
  rw [←mul_assoc] at t
  have v:=posSemidef_conjTranspose_mul_self (R*D+S*D) |>.trace_nonneg
  have eq:trace (D*S*(S*D))=trace (S*D*(D*S)):=trace_mul_comm _ _
  rw [e,f]
  simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_mul,h,r.1.eq,s.1.eq,
    add_mul,mul_add,sub_mul,mul_sub,trace_add,trace_sub] at v ⊢
  have u:0≤trace (S*D*(R*D)):=by
    rw [←mul_assoc,trace_mul_cycle,←mul_assoc]
    exact t
  linarith


end Cluster
end UV.Conversion
