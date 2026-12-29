import UV.OpticalEndpointBundleCutProduct

/-! Bounded restrictions of L² representatives along maps dominated by the target measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


variable {X:Type} [MeasurableSpace X] {μ ν:Measure X} (f:X→X) (m:Measurable f) (h:ν.map f≤μ)

include m h
theorem pull_ae {p:X→Prop} (a:∀ᵐ x ∂μ,p x) : ∀ᵐ x ∂ν,p (f x) :=
  ae_of_ae_map m.aemeasurable ((ae_mono h) a)

theorem pull_mem (v:Lp ℂ 2 μ) : MemLp (v ∘ f) 2 ν :=
  (memLp_map_measure_iff (Lp.stronglyMeasurable v).aestronglyMeasurable
    m.aemeasurable).mp ((Lp.memLp v).mono_measure h)

def pull : Lp ℂ 2 μ→L[ℂ]Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun:=fun v=>(pull_mem f m h v).toLp _
      map_add' :=by
        intro v w
        let a:=fun z=>(pull_mem f m h z).toLp _
        apply Lp.ext
        filter_upwards [(pull_mem f m h (v+w)).coeFn_toLp,(pull_mem f m h v).coeFn_toLp,
          (pull_mem f m h w).coeFn_toLp,Lp.coeFn_add (a v) (a w),
          pull_ae f m h (Lp.coeFn_add v w)] with x e d b y j
        change a (v+w) x=(a v+a w) x
        rw [y,Pi.add_apply]
        exact e.trans (j.trans (congrArg₂ (·+·) d.symm b.symm))
      map_smul' :=by
        intro c v
        let a:=fun z=>(pull_mem f m h z).toLp _
        apply Lp.ext
        filter_upwards [(pull_mem f m h (c • v)).coeFn_toLp,(pull_mem f m h v).coeFn_toLp,
          Lp.coeFn_smul c (a v),pull_ae f m h (Lp.coeFn_smul c v)] with x e d y j
        change a (c • v) x=(c • a v) x
        rw [y,Pi.smul_apply]
        exact e.trans (j.trans (congrArg (c • ·) d.symm)) }
    1 (by
      intro v
      change ‖(pull_mem f m h v).toLp _‖≤1*‖v‖
      rw [one_mul,Lp.norm_toLp,Lp.norm_def,
        ←eLpNorm_map_measure (Lp.stronglyMeasurable v).aestronglyMeasurable m.aemeasurable]
      exact ENNReal.toReal_mono (Lp.memLp v).2.ne (eLpNorm_mono_measure v h))

theorem pull_rep (v:Lp ℂ 2 μ) : ∀ᵐ x ∂ν,pull f m h v x=v (f x) :=
  (pull_mem f m h v).coeFn_toLp


end Magnetic

end UV.OpticalMoment
