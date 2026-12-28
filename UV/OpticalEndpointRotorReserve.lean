import UV.OpticalEndpointRotorTransfer
import UV.OpticalEndpointCircleNormalize

/-! A common bound on the entire prepared diagonal sum, uniform over every translated charged lattice. -/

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

variable (l : ℤ) (N : ℕ) (d : Preparation)

theorem uniform_vacuum_sum :
    ∃ D : ℝ,∀ y : Spatial,
      (∫⁻ q,‖d.folded ((M.placed y).kernelAt l N) q‖ₑ ∂Measure.count.prod M.geometry)
        ≤ ENNReal.ofReal D := by
  obtain ⟨C,_,h⟩:=M.uniform_kernelAt_bound l N
  obtain ⟨D,dD,b⟩:=M.total_cost Power.unit C
  refine ⟨∑' i,D*‖d.v i‖^2,fun y=>?_⟩
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count,ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) (d.trace.mul_left D)]
  apply ENNReal.tsum_le_tsum
  intro k
  refine le_trans ?_ ((b (d.v k) (d.v k)).trans_eq ?_)
  · apply lintegral_mono_ae
    filter_upwards [M.good_geo] with q hq
    rw [toll,pay_one,mul_one]
    exact h y _ _ q hq
  congr 1
  ring

theorem joint_folded {X : Type} [MeasurableSpace X] {f : X→Spatial} (mf : Measurable f) :
    Measurable (fun q : X × ℕ × M.History=>d.folded ((M.placed (f q.1)).kernelAt l N) q.2) := by
  let g (q : ℕ × X × M.History):=d.folded ((M.placed (f q.2.1)).kernelAt l N) (q.1,q.2.2)
  have m : Measurable g := measurable_from_prod_countable_right (fun i=>
    M.varying_kernel l N (q:=fun q : X × M.History=>q.2) measurable_snd
      (y:=fun q=>f q.1) (mf.comp measurable_fst) (d.v i) (d.v i))
  exact m.comp (f:=fun q : X × ℕ × M.History=>(q.2.1,q.1,q.2.2)) (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem average_folded {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X→Spatial} (mf : Measurable f) :
    Integrable (fun q : X × ℕ × M.History=>d.folded ((M.placed (f q.1)).kernelAt l N) q.2)
      (μ.prod (Measure.count.prod M.geometry)) := by
  obtain ⟨D,h⟩:=M.uniform_vacuum_sum l N d
  refine ⟨(M.joint_folded l N d mf).aestronglyMeasurable,?_⟩
  apply (lintegral_prod_le (fun q : X × ℕ × M.History=>‖d.folded ((M.placed (f q.1)).kernelAt l N) q.2‖ₑ) (μ:=μ) (ν:=Measure.count.prod M.geometry)).trans_lt
  refine (lintegral_mono (fun x=>h (f x))).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end Model

end UV.OpticalMoment
