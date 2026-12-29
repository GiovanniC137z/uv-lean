import UV.OpticalEndpointOrderedSignal

/-! The full transverse and temporal source belongs to a common real Hilbert space. Its coordinate functions are jointly measurable in the path and the winding. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabOrder

theorem sample_lp (p:M.Path) (a:Address) (n:LiftIndex) :
    MemLp (M.sampleMode p a n) 2 spectrumLaw := by
  have m:Measurable (M.sampleMode p a n) :=
    M.sample_m (p:=fun _=>p) (a:=fun _=>a) (n:=fun _=>n)
      measurable_const measurable_const measurable_const measurable_id
  apply (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
  have w:=m.norm.pow_const (2:ℕ)
  refine ⟨w.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,spectrumLaw,lintegral_prod _ w.enorm.aemeasurable,
    lintegral_count,tsum_fintype,ENNReal.sum_lt_top]
  rintro ⟨b,i⟩ _
  let g:=fun z:Photon=>M.sampleMode p a n ((b,i),z)
  have k:Measurable g:=m.comp (f:=fun z:Photon=>((b,i),z)) (measurable_const.prodMk measurable_id)
  have l:MemLp g 2 photonLaw := by
    by_cases hp:M.inside p
    · have y:=M.source_lp hp a n (channel i)
      refine (y.norm.const_mul ‖M.waveUnit‖).mono' k.aestronglyMeasurable ?_
      filter_upwards with z
      simp only [g,sampleMode,if_pos hp,norm_mul]
      exact mul_le_mul_of_nonneg_left (splitReal_norm ..) (norm_nonneg _)
    · simp only [g,sampleMode,if_neg hp]
      exact MemLp.zero'
  exact ((memLp_two_iff_integrable_sq_norm k.aestronglyMeasurable).mp l).hasFiniteIntegral

def current (p:M.Path) (a:Address) (n:LiftIndex) : NoiseSpace :=
  (M.sample_lp p a n).toLp _
theorem current_ae (p:M.Path) (a:Address) (n:LiftIndex) :
    (M.current p a n:Signal→ℝ) =ᵐ[spectrumLaw] M.sampleMode p a n :=
  MemLp.coeFn_toLp _

theorem current_rev (p:M.Path) (t:ℝ) (x y:Spatial) (n:LiftIndex) :
    M.current p (t,y,x) (-n)= -M.current p (t,x,y) n := by
  apply Lp.ext
  filter_upwards [M.current_ae p (t,y,x) (-n),M.current_ae p (t,x,y) n,
    Lp.coeFn_neg (M.current p (t,x,y) n)] with q a b h
  rw [a,h,Pi.neg_apply,b,M.sample_neg]

theorem current_m (v:NoiseSpace) :
    Measurable (fun q:M.Path × Address × LiftIndex=>inner ℝ v (M.current q.1 q.2.1 q.2.2)) := by
  let f:=fun u:(M.Path × Address × LiftIndex) × Signal=>M.sampleMode u.1.1 u.1.2.1 u.1.2.2 u.2*v u.2
  have mf:Measurable f:=(M.sample_m measurable_fst.fst measurable_fst.snd.fst
    measurable_fst.snd.snd measurable_snd).mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  have eq (q:M.Path × Address × LiftIndex):inner ℝ v (M.current q.1 q.2.1 q.2.2)=
      ∫ z,f (q,z) ∂spectrumLaw := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [M.current_ae q.1 q.2.1 q.2.2] with z h
    simp only [f,RCLike.inner_apply,conj_trivial,h]
  simp_rw [eq]
  exact (mf.stronglyMeasurable.integral_prod_right' (ν:=spectrumLaw)).measurable

end Model

end UV.OpticalMoment
