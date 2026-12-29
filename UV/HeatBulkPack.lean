import UV.HeatBulkString
import UV.HeatBulkShift

/-! Pass from entrywise controls to the complete matrix, including the inverses of the two separately conjugated perturbations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}
variable [Fintype I] {P K L U:Table I}
variable [DecidableEq I]


variable {A B C:Family Ω I} {M:Mesh I} {D:Rates} {Q:Table I} {p:I→ℂ}

theorem assemble (hk:Row M 1 D.K) (hH:Row M (D.s/2) D.H) (hg:pureGauge p)
    (sk:∀ x s,Sized D M (A x s) ∧ Sized D M (B x s) ∧ Sized D M (C x s))
    (h:∀ i j,Charged μ c (bare D M i j) (Q i j)
      (fun x _ s=>A x s i j) (fun x _ s=>twist p (B x s) i j)
      (fun x _ s=>twist (-p) (C x s) i j)):
    Packet μ c (dressed D M) (bare D M) Q (keep A) (gauge p B) (gauge (-p) C):=by
  have hq:pureGauge (-p):=fun i=>by rw [Pi.neg_apply,map_neg,hg i]
  choose L a b d using fun i j=>(h i j).pair
  have f:NN (dressed D M):=(paid_dressed D M hH).nn
  refine ⟨fun i j=>(h i j).base,fun i j=>(h i j).plus,fun i j=>(h i j).minus,
    ?_,?_,?_,f,⟨Matrix.of L,a,b,d⟩,fun i j=>(h i j).contact⟩
  · intro x t s
    have r:=(sk x s).1
    exact ⟨r.skew,below_R M D.K0 hk D.b0 D.s0.le D.s1 D.pert r.below r.skew t.property⟩
  · intro x t s
    have r:=(sk x s).2.1
    exact ⟨twist_skew p r.skew hg,phase_budget M D.K0 hk D.b0 D.s0.le D.s1 D.pert
      r.below r.skew hg t.property⟩
  · intro x t s
    have r:=(sk x s).2.2
    exact ⟨twist_skew (-p) r.skew hq,phase_budget M D.K0 hk D.b0 D.s0.le D.s1 D.pert
      r.below r.skew hq t.property⟩

end Fluctuation
end UV.HeatBulk
