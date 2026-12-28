import UV.OpticalEndpointCircleJoint

/-! A positive trace-class input is presented by the columns of a Hilbert–Schmidt factor. The columns may also be weighted, nonorthogonal pure states. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

structure Preparation where
  v : ℕ→State
  trace : Summable (fun i=>‖v i‖^2)
  nz : ∃ i,v i≠0

namespace Preparation

def fromRoot (b : HilbertBasis ℕ ℂ State) (S : State →L[ℂ] State)
    (h : S≠0) (hs : Summable (fun i=>‖S (b i)‖^2)) : Preparation where
  v i:=S (b i)
  trace:=hs
  nz:=by
    by_contra! hz
    apply h
    apply ContinuousLinearMap.ext
    intro x
    have e := (b.hasSum_repr x).mapL S
    have z : HasSum (fun _ : ℕ=>(0:State)) (S x) := by
      simpa only [map_smul,hz,smul_zero] using e
    exact z.unique hasSum_zero

def mixture (p : ℕ→ℝ) (e : ℕ→State) (u : ∀ i,‖e i‖=1)
    (nn : ∀ i,0≤p i) (nz : ∃ i,0<p i) (hs : Summable p) : Preparation where
  v i:=sqrt (p i) • e i
  trace:=by
    simpa only [norm_smul,u,mul_one,Real.norm_of_nonneg (sqrt_nonneg _),
      Real.sq_sqrt (nn _)] using hs
  nz:=by
    obtain ⟨i,h⟩:=nz
    refine ⟨i,norm_pos_iff.mp ?_⟩
    rw [norm_smul,u,mul_one,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact sqrt_pos.mpr h

open UV.FixedShell
variable (d : Preparation)

def folded {Z : Type} (A : State→State→Z→ℂ) (q : ℕ × Z) :=
  A (d.v q.1) (d.v q.1) q.2

theorem trace_bound {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {A : State→State→Z→ℂ} (m : ∀ v w,Measurable (A v w))
    (b : ∃ D : ℝ,0≤D ∧ ∀ v w : State, Integrable (A v w) μ ∧
      (∫ q,‖A v w q‖ ∂μ)≤‖v‖*(D*‖w‖)) :
    Integrable (d.folded A) (Measure.count.prod μ) := by
  have h : Measurable (d.folded A) := measurable_from_prod_countable_right (fun i=>m (d.v i) (d.v i))
  obtain ⟨D,_,a⟩:=b
  refine (integrable_prod_iff h.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun i=>(a (d.v i) (d.v i)).1,integrable_count_iff.mpr ?_⟩
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ (d.trace.mul_left D)
  intro i
  rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
  exact (a (d.v i) (d.v i)).2.trans_eq (by ring)

end Preparation

end Model

end UV.OpticalMoment
