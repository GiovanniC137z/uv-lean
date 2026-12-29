import UV.OpticalEndpointBundleParseval
import UV.OpticalEndpointBundleUniform

/-! The actual plane wave times a vector of the spatial basis, restricted to the original carrier slab. -/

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



open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
variable {I:Type} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
   (d:HilbertBasis I ℂ (Lp ℂ 2 μ))

def probeWave (v:Lp ℂ 2 μ) (ξ:ℝ) (z:ℝ × X) := conj (UV.openingFourierWave ξ z.1)*v z.2

omit [IsFiniteMeasure μ] in
theorem probeWave_m (v:Lp ℂ 2 μ) :
    Measurable (fun p:ℝ × ℝ × X=>probeWave μ v p.1 p.2) := by
  refine (Complex.continuous_conj.measurable.comp ?_).mul
    ((Lp.stronglyMeasurable v).measurable.comp measurable_snd.snd)
  unfold UV.openingFourierWave
  fun_prop

theorem wave_norm (v:Lp ℂ 2 μ) (ξ:ℝ) :
    MemLp (probeWave μ v ξ) 2 (M.spaceTime μ) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((probeWave_m μ v).comp measurable_prodMk_left).aestronglyMeasurable).mpr
  simp only [Function.comp_apply,probeWave,norm_mul,Complex.norm_conj,UV.opening_fourier_wave_norm,one_mul]
  exact ((Lp.memLp v).integrable_norm_pow (p:=2) (by norm_num)).comp_snd M.slab

def probe (v:Lp ℂ 2 μ) (ξ:ℝ) := (M.wave_norm μ v ξ).toLp _

theorem probe_rep (v:Lp ℂ 2 μ) (ξ:ℝ) : ⇑(M.probe μ v ξ)=ᵐ[M.spaceTime μ]probeWave μ v ξ :=
  (M.wave_norm μ v ξ).coeFn_toLp

theorem probe_strong {J:Type} [Countable J] (b:HilbertBasis J ℂ (Lp ℂ 2 (M.spaceTime μ)))
    (v:Lp ℂ 2 μ) : StronglyMeasurable (M.probe μ v):=by
  refine from_coordinates b fun i=>?_
  have e:(fun ξ=>⟪b i,M.probe μ v ξ⟫)=
      fun ξ=>∫ z,probeWave μ v ξ z * conj (b i z) ∂M.spaceTime μ:=by
    funext ξ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [M.probe_rep μ v ξ] with z h
    rw [h,RCLike.inner_apply]
  rw [e]
  exact ((probeWave_m μ v).mul (Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable (b i)).measurable.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

def ports {J:Type} [Countable J] (b:HilbertBasis J ℂ (Lp ℂ 2 (M.spaceTime μ))) :
    Waves (I × ℝ) (Lp ℂ 2 (M.spaceTime μ)) where
  ψ z:=M.probe μ (d z.1) z.2
  m:=by
    apply from_coordinates b
    intro j
    exact measurable_from_prod_countable_right fun i=>
      (stronglyMeasurable_const.inner (M.probe_strong μ b (d i))).measurable

end Model

end UV.OpticalMoment
