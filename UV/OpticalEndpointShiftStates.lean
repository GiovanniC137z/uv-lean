import UV.OpticalEndpointShiftOrbits

/-! All square-summable angular sections on the permitted orbits. Outgoing modes are permuted by the net shift of the word. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace BundleGap
variable (B:BundleGap)

abbrev Vector := lp (fun _ : B.Sector=>RadialL2) 2

theorem vector_sq (v:B.Vector) : HasSum (fun j:B.Sector=>‖v j‖^2) (‖v‖^2) := by
  simpa using lp.hasSum_norm (p:=2) (by norm_num) v

theorem vector_two (v:B.Vector) : MemLp (fun j:B.Sector=>‖v j‖) 2 Measure.count := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    integrable_count_iff]
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (B.vector_sq v).summable


theorem shifted_sum (e:B.Sector ≃ B.Sector) (v w:B.Vector) :
    Integrable (fun j:B.Sector=>‖v j‖*‖w (e j)‖) Measure.count ∧
    (∫ j:B.Sector,‖v j‖*‖w (e j)‖ ∂Measure.count)≤‖v‖*‖w‖ := by
  have h:=e.hasSum_iff.mpr (B.vector_sq w)
  have z:MemLp (fun j:B.Sector=>‖w (e j)‖) 2 Measure.count:=by
    rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,integrable_count_iff]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h.summable
  refine ⟨(B.vector_two v).integrable_mul z,?_⟩
  have a:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun j=>‖v j‖) (g:=fun j=>‖w (e j)‖)
    (ae_of_all Measure.count fun _=>norm_nonneg _) (ae_of_all Measure.count fun _=>norm_nonneg _)
    (by simpa using B.vector_two v) (by simpa using z)
  have c : (∫ j:B.Sector,‖v j‖^2 ∂Measure.count)=‖v‖^2 := by
    rw [integral_countable' ((B.vector_two v).integrable_sq)]
    simpa only [count_real_singleton,one_smul] using (B.vector_sq v).tsum_eq
  have d : (∫ j:B.Sector,‖w (e j)‖^2 ∂Measure.count)=‖w‖^2 := by
    rw [integral_countable' z.integrable_sq]
    simpa only [count_real_singleton,one_smul] using h.tsum_eq
  simpa only [rpow_two,←sqrt_eq_rpow,c,d,sqrt_sq (norm_nonneg _)] using a

structure Trace where
  col : ℕ→B.Vector
  hs : Summable (fun i=>‖col i‖^2)
  live : ∃ i,col i≠0

def columns (b:HilbertBasis ℕ ℂ B.Vector) (S:B.Vector→L[ℂ] B.Vector)
    (h:S≠0) (hs:Summable (fun i=>‖S (b i)‖^2)) : B.Trace where
  col i:=S (b i)
  hs:=hs
  live:=by
    by_contra! hz
    apply h
    apply ContinuousLinearMap.ext
    intro x
    have e:=(b.hasSum_repr x).mapL S
    have z:HasSum (fun _ : ℕ=>(0:B.Vector)) (S x) := by
      simpa only [map_smul,hz,smul_zero] using e
    exact z.unique hasSum_zero

variable {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν]
abbrev Fibres (Y:Type) := B.Sector→RadialL2→RadialL2→Y→ℂ
def diagonal (e:B.Sector ≃ B.Sector) (A:B.Fibres Y) (v w:B.Vector) (q:B.Sector × Y):=A q.1 (v q.1) (w (e q.1)) q.2
def prepared (e:B.Sector ≃ B.Sector) (A:B.Fibres Y) (d:B.Trace) (q:ℕ × B.Sector × Y):=
  B.diagonal e A (d.col q.1) (d.col q.1) q.2

def BoundedFibres (A:B.Fibres Y) (ν:Measure Y) :=
  (∀ j v w,Measurable (A j v w)) ∧ ∃ D:ℝ,0≤D ∧ ∀ j v w,
    Integrable (A j v w) ν ∧ (∫ q,‖A j v w q‖ ∂ν)≤‖v‖*(D*‖w‖)


end BundleGap

end UV.OpticalMoment
