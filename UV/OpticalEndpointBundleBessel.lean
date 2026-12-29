import UV.OpticalEndpointBundleMeasure

/-! Extension of the Parseval estimate from test vectors to the complete Hilbert space. Fatou gives the initial contraction without any continuity premise on the transform. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Z:Type} [MeasurableSpace Z] {ν:Measure Z}

structure Waves (Z H:Type) [MeasurableSpace Z] [NormedAddCommGroup H] where
  ψ:Z→H
  m:StronglyMeasurable ψ

namespace Waves
variable (w:Waves Z H) (μ:Measure Z)
def coeff (x:H) (z:Z):=⟪w.ψ z,x⟫
theorem coeff_m (x:H) : Measurable (w.coeff x):=
  (w.m.inner (𝕜:=ℂ) stronglyMeasurable_const).measurable

def power (x:H):=∫⁻ z,ENNReal.ofReal (‖w.coeff x z‖^2) ∂μ

def bessel := ∀ x,w.power μ x≤ENNReal.ofReal (‖x‖^2)
def tight := ∀ x,w.power μ x=ENNReal.ofReal (‖x‖^2)

theorem contract {D:Type} {e:D→H} (de:DenseRange e)
    (p:∀ d,w.power μ (e d)=ENNReal.ofReal (‖e d‖^2)) : w.bessel μ := by
  intro x
  obtain ⟨u,hu,lim⟩:=mem_closure_iff_seq_limit.mp (de x)
  have val (n:ℕ) : w.power μ (u n)=ENNReal.ofReal (‖u n‖^2):=by
    obtain ⟨a,h⟩:=hu n
    rw [←h,p]
  let f:=fun n z=>ENNReal.ofReal (‖w.coeff (u n) z‖^2)
  have k (z:Z) : liminf (fun n=>f n z) atTop=ENNReal.ofReal (‖w.coeff x z‖^2) := by
    have c:Continuous (fun y:H=>ENNReal.ofReal (‖⟪w.ψ z,y⟫‖^2)):=
      ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun y:H=>‖⟪w.ψ z,y⟫‖^2))
    exact (c.continuousAt.tendsto.comp lim).liminf_eq
  have l:Tendsto (fun n=>w.power μ (u n)) atTop (𝓝 (ENNReal.ofReal (‖x‖^2))) := by
    simp_rw [val]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (lim.norm.pow 2)
  rw [power]
  simp_rw [←k]
  exact (lintegral_liminf_le (f:=f) fun n=>((w.coeff_m _).norm.pow_const 2).ennreal_ofReal).trans_eq
    l.liminf_eq

variable (h:w.bessel μ)
include h in
theorem square (x:H) : Integrable (fun z=>‖w.coeff x z‖^2) μ := by
  refine ⟨((w.coeff_m x).norm.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact (h x).trans_lt ENNReal.ofReal_lt_top

include h in
theorem l2 (x:H) : MemLp (w.coeff x) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (w.coeff_m x).aestronglyMeasurable).mpr (w.square μ h x)

def image (h:w.bessel μ) (x:H) := (w.l2 μ h x).toLp _

theorem image_rep (x:H) : ⇑(w.image μ h x)=ᵐ[μ] w.coeff x :=(w.l2 μ h x).coeFn_toLp

theorem image_mass (x:H) : ENNReal.ofReal (‖w.image μ h x‖^2)=w.power μ x := by
  rw [norm_mass,ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp _).integrable_norm_pow (p:=2) (by norm_num)) (ae_of_all _ fun _=>sq_nonneg _)]
  exact lintegral_congr_ae ((w.image_rep μ h x).mono fun _ e=>by dsimp only;rw [e])

end Waves

end Magnetic

end UV.OpticalMoment
