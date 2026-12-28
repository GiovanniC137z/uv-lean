import UV.OpticalEndpointGapChart
import UV.ChargedPositiveLowest
import UV.ChargedComplexRadial

/-! The free preparation is an actual normalized positive lowest Dirichlet mode in the signed sector. The coefficient in the singular potential is the square of the integer, for either sign. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

structure Free (j : Gap.Sector) where
  v : RadialL2
  normalized : ‖v‖=1
  e : ℝ
  u : ℝ→ℝ
  g : ℝ→ℝ
  rep : ∀ᵐ r ∂radialMeasure,v r=(u r:ℂ)
  eigen : NormalizedDirichletMode (j.val:ℝ) e u g
  pos : ∀ r∈Ioo (0:ℝ) 1,0<u r
  lowest : ∀ E z w,NormalizedDirichletMode (j.val:ℝ) E z w → e≤E

theorem signed_mode {j:Gap.Sector} {e:ℝ} {u g:ℝ→ℝ} :
    NormalizedDirichletMode (j.val:ℝ) e u g ↔
      NormalizedDirichletMode (3*angularScale j) e u g := by
  have a : 3*angularScale j=|(j.val:ℝ)| := by unfold angularScale;ring
  have b (r:ℝ) : UV.CollarEigenmode.potential (3*angularScale j) r=
      UV.CollarEigenmode.potential (j.val:ℝ) r := by rw [a];simp [UV.CollarEigenmode.potential]
  constructor <;> intro h <;> refine ⟨h.cont,h.zero,h.one,h.first,?_,h.normalized⟩ <;>
    simpa only [b] using h.second

theorem free_exists (j:Gap.Sector) : Nonempty (Free j) := by
  obtain ⟨w,u,g,hw,_,rep,_,eig,pos⟩:=lowest_positive_green_mode (angularScale_pos j)
  have a : ∀ᵐ r ∂radialMeasure,radialComplexLift w r=(u r:ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL w,rep] with r h t
    change radialComplexLift w r=(w r:ℂ) at h
    rw [h,t]
  have n : ‖radialComplexLift w‖=1 := by
    have d : ‖radialComplexLift w‖^2=‖w‖^2 := by
      rw [Lp.norm_def,Lp.norm_def]
      have d : eLpNorm (radialComplexLift w) 2 radialMeasure=eLpNorm w 2 radialMeasure := by
        apply eLpNorm_congr_norm_ae
        filter_upwards [a,rep] with r h t
        rw [h,t,Complex.norm_real]
      rw [d]
    rw [hw] at d
    nlinarith [norm_nonneg (radialComplexLift w)]
  exact ⟨⟨_,n,_,u,g,a,signed_mode.mpr eig,pos,fun E z y h=>
    (lowest_classical_mode (angularScale_pos j)).2 E z y (signed_mode.mp h)⟩⟩

def free (j:Gap.Sector) : Free j := Classical.choice (free_exists j)

end Hopping

end UV.OpticalMoment
