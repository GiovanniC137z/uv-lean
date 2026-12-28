import UV.OpticalEndpointRotorKinetic
import UV.OpticalEndpointSingletShift

/-! The spatial Wilson twist acts by translation in the physical Fourier symbol. Differentiation at fixed initial holonomy produces the unwrapped Brownian displacement, even for a lifted winding chord. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Rotor
open CircleClock ProbabilityTheory

open UV.FixedShell Model

theorem displacement_phase (x : Spatial) (z : Cell) :
    displacementEnd x z=omegaPhase (inner ℝ x (WithLp.toLp 2 z : Spatial)) := by
  have h : inner ℝ x (WithLp.toLp 2 z : Spatial)=∑ i,x i*z i := by
    simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  rw [h,omegaPhase,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  simp only [displacementEnd,openingFourierWave,Complex.ofReal_mul]

theorem twisted_chord (L : ℝ) (u : Cell) (k : Spatial) (z : Cell) :
    displacementEnd k z*omegaWilsonTwist (angleAt u) (WithLp.toLp 2 z) L=
      displacementEnd (k+bias L u) z := by
  rw [chord_product,displacement_phase (bias L u),omegaWilsonTwist,bias,real_inner_smul_left,div_eq_inv_mul]

theorem spin_symbol (M : Model) (L : ℝ) (u : Cell) {r : ℝ} (hr : 0<r) (k : Spatial) :
    M.constitutive.zoomSymbol M.constitutive.spinSeed r (k+bias L u)=
      (M.g*(∫ z,displacementEnd k z*omegaWilsonTwist (angleAt u) (WithLp.toLp 2 z) L
        ∂displacementLaw (M.constitutive.width r)).re) • (k+bias L u) := by
  simp_rw [twisted_chord]
  exact M.displacement_spin hr _

def displacementMark (T V₀ : ℝ) (z : Noise) (t : ℝ) (d : Spatial) :=
  inner ℝ (WithLp.toLp 2 (fun i=>motion T z i t) : Spatial) d/sqrt V₀

theorem twist_factor (T V₀ e t : ℝ) {L : ℝ} (hL : 0<L) (x : Cell) (z : Noise) (d : Spatial) :
    omegaWilsonTwist (lifted T L V₀ e x z t) d L=
      omegaWilsonTwist (angleAt x) d L * Complex.exp ((e:ℂ)*((displacementMark T V₀ z t d:ℂ)*Complex.I)) := by
  rw [omegaWilsonTwist,omegaWilsonTwist,lifted,inner_add_left,real_inner_smul_left]
  have a (u v : ℝ) : (u+e*L/sqrt V₀*v)/L=u/L+e*(v/sqrt V₀) := by
    rw [add_div]
    congr 1
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    calc
      _ = (e*(v*(sqrt V₀)⁻¹))*(L*L⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hL.ne',mul_one]
  rw [a,omegaPhase,omegaPhase,Complex.ofReal_add,Complex.ofReal_mul,add_mul,
      Complex.exp_add,mul_assoc (e:ℂ)]
  rfl

theorem twist_derivative (T V₀ t : ℝ) {L : ℝ} (hL : 0<L) (x : Cell) (z : Noise) (d : Spatial) :
    HasDerivAt (fun e=>omegaWilsonTwist (lifted T L V₀ e x z t) d L)
      (omegaWilsonTwist (angleAt x) d L*((displacementMark T V₀ z t d:ℂ)*Complex.I)) 0 := by
  simp_rw [twist_factor T V₀ _ t hL]
  let a:=(displacementMark T V₀ z t d:ℂ)*Complex.I
  simpa [a] using (((Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const a).cexp.const_mul
    (omegaWilsonTwist (angleAt x) d L))

theorem twist_unit (T L V₀ e t : ℝ) (x : Cell) (z : Noise) (d : Spatial) :
    ‖omegaWilsonTwist (lifted T L V₀ e x z t) d L‖=1 := omega_phase_norm _

end Rotor

end UV.OpticalMoment
