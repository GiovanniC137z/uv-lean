import UV.OpticalEndpointCircleReflection
import UV.OpticalEndpointBundleBinet

/-! Integration of positive complex reflected forms. Closedness under limits uses both the real and imaginary parts. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


def positive (z:ℂ) := 0≤z.re ∧ z.im=0

theorem positive_closure {I:Type} {l:Filter I} [l.NeBot] {u:I→ℂ} {z:ℂ}
    (a:∀ i,positive (u i)) (h:Tendsto u l (𝓝 z)) : positive z := by
  refine ⟨ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp h)
    (fun i=>(a i).1),?_⟩
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp h)
    (tendsto_const_nhds.congr fun i=>(a i).2.symm)

theorem positive_sum {I:Type} (s:Finset I) (g:I→ℂ) (a:∀ i∈s,positive (g i)) :
    positive (∑ i∈s,g i) := by
  rw [positive,Complex.re_sum,Complex.im_sum]
  exact ⟨Finset.sum_nonneg fun i h=>(a i h).1,Finset.sum_eq_zero fun i h=>(a i h).2⟩


end Magnetic

end UV.OpticalMoment
