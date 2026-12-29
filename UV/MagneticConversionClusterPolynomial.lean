import UV.MagneticConversionClusterConnected
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Cumulants as polynomial functions of all subset moments, with uniform bounds on each bounded table. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {I:Type} [LinearOrder I] [Fintype I]

theorem connected_smooth (s:Finset I):ContDiff ℝ 1 (fun M:Table I=>connected M s):=by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h:s.Nonempty
    · simp_rw [cumulant _ h]
      apply (contDiff_apply ℝ ℂ s).sub
      apply ContDiff.sum
      exact fun t ht=>(ih t (smaller ht)).mul (contDiff_apply ℝ ℂ (s\t))
    have e:∀ M:Table I,connected M s=0:=fun M=>by rw [connected,dif_neg h]
    simp_rw [e]
    exact contDiff_const

theorem linked_control (s:Finset I) (R:ℝ):
    ∃ K:ℝ,0≤K ∧ (∀ M:Table I,‖M‖≤R→‖connected M s‖≤K) ∧
      ∀ M N:Table I,‖M‖≤R→‖N‖≤R→‖connected M s-connected N s‖≤K*‖M-N‖:=by
  have c:=isCompact_closedBall (0:Table I) R
  have g:=connected_smooth s
  obtain ⟨C,h⟩:=c.exists_bound_of_continuousOn g.continuous.continuousOn
  obtain ⟨D,f⟩:=c.exists_bound_of_continuousOn (g.continuous_fderiv le_rfl).continuousOn
  refine ⟨max 0 (max C D),le_max_left _ _,fun M m=>?_,fun M N m n=>?_⟩
  · exact (h M (by simpa using m)).trans (le_max_of_le_right (le_max_left _ _))
  apply (convex_closedBall (0:Table I) R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=fun M=>connected M s) (fun x _=>g.differentiable le_rfl x)
    (fun x hx=>(f x hx).trans (le_max_of_le_right (le_max_right _ _)))
  · simpa using n
  · simpa using m


end Cluster
end UV.Conversion
