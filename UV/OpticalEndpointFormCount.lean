import UV.OpticalEndpointFormOccupied
import UV.OpticalEndpointFormLevels

/-! The canonical occupation projectors sum to the number form. A finite row subset costs at most the full number, uniformly in its size. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]

theorem ann_exact (i:K) (x:Test K Γ):
    ‖annihilator i (embed _ x)‖^2=
    ∑ a∈x.support,if i∈a.1 then ‖x a‖^2 else 0:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),←ContinuousLinearMap.adjoint_inner_right,
    occupation_adjoint]
  change (⟪embed _ x,creator i (annihilator i (embed _ x))⟫).re=_
  rw [resolve,sum_inner,←resolve,Complex.re_sum]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [inner_smul_left,basis_pair,occupy,embed_at]
  split
  · rw [Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re]
  simp

theorem ann_sum (x:Test K Γ) (F:Finset K):
    ∑ i∈F,‖annihilator i (embed _ x)‖^2≤number x:=by
  simp_rw [ann_exact]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _=>?_
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have u:F.filter (fun i=>i∈a.1)⊆a.1:=fun _ h=>(Finset.mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card u)) (sq_nonneg _)

omit [DecidableEq I] in
theorem ann_injected (x:Test K Γ) (F:Finset I) {p:I→K} (hp:Function.Injective p):
    ∑ i∈F,‖annihilator (p i) (embed _ x)‖^2≤number x:=by
  simpa only [Finset.sum_image hp.injOn] using ann_sum x (F.image p)

end Band

end UV.WilsonForm
