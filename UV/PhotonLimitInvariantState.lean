import UV.PhotonLimitPairKernel

/-! Characteristic invariance on all test vectors implies invariance in law against every bounded weakly continuous observation of the tempered field. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]


variable [IsTopologicalAddGroup F]
namespace State
variable {D:Law} {R:State D F} {p:Gauge F} {B:ℝ}
def together (p:Gauge F) (T:F→L[ℝ] F):Gauge F where
  w x:=p.w x+p.w (T x)
  nn x:=add_nonneg (p.nn x) (p.nn _)
  zero:=by rw [map_zero,p.zero,add_zero]
  ct:=p.ct.add ((show ContinuousAt p.w (T 0) by rw [map_zero];exact p.ct).comp T.continuous.continuousAt)

theorem Controlled.invariant (h:R.Controlled p B) (T:F→L[ℝ] F) (e:∀ f,R.char (T f)=R.char f)
    (g:Observation F):(R.pull T).observe g=R.observe g:=by
  have a:(R.pull T).Controlled (together p T) B:=by
    obtain ⟨s,i,u,b,r⟩:=h
    exact ⟨s,i,u,b,fun ω f=>(r ω (T f)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (p.nn f)) (u ω))⟩
  have b:R.Controlled (together p T) B:=by
    obtain ⟨s,i,u,b,r⟩:=h
    exact ⟨s,i,u,b,fun ω f=>(r ω f).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (p.nn _)) (u ω))⟩
  have l:Weak (A:=fun _=>D) (fun _=>R.pull T) R:=by
    apply weak (fun _=>a) b
    intro f
    rw [←e f]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds (l g).2.2
end State

end Testing
end UV.PhotonLimit
