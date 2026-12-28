import UV.ContinueOmegaResultTwist
import UV.OpticalEndpointMask

/-! The interval Fourier mark as an oriented square root of the free-end Maxwell covariance. No bridge condition is imposed at the far end of the slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Rotor

theorem mark_m : Measurable (Function.uncurry omegaRotorMark) := by
  apply Flow.moving_integral (u:=fun _=>0) (v:=Prod.fst) (F:=fun q u=>normalAngularPhase q.2 u)
    measurable_const measurable_fst
  change Measurable (fun z : (ℝ × ℝ) × ℝ=>Complex.exp (-Complex.I*(z.1.2:ℂ)*(z.2:ℂ)))
  fun_prop

theorem mark_c (ν : ℝ) : Continuous (fun t=>omegaRotorMark t ν) :=
  intervalIntegral.continuous_primitive (μ:=volume)
    (f:=normalAngularPhase ν) (fun a b=>
      (show Continuous (normalAngularPhase ν) by unfold normalAngularPhase; fun_prop).intervalIntegrable a b) 0

theorem mark_conj (t ν : ℝ) : conj (omegaRotorMark t (-ν))=omegaRotorMark t ν := by
  simp only [omegaRotorMark,intervalIntegral,map_sub,←integral_conj]
  have e (u : ℝ) : conj (normalAngularPhase (-ν) u)=normalAngularPhase ν u := by
    simp only [normalAngularPhase,←Complex.exp_conj,map_mul,map_neg,Complex.conj_I,
      Complex.ofReal_neg,Complex.conj_ofReal]
    congr 1
    ring
  simp only [e]

def wave (V t ν : ℝ) := omegaRotorMark t (-ν)/(sqrt (2*π*V):ℂ)

theorem contract {V : ℝ} (hV : 0<V) (i j : Fin 3) (s t ν : ℝ) :
    (if i=j then wave V s ν*conj (wave V t ν) else 0)=omegaRotorLine i j V s t ν := by
  by_cases h : i=j
  · rw [if_pos h,omegaRotorLine,if_pos h,wave,wave,map_div₀,mark_conj,Complex.conj_ofReal,
      div_mul_div_comm,←sq,←Complex.ofReal_pow,sq_sqrt (by positivity),Complex.ofReal_mul]
    ring
  simp [h,omegaRotorLine]

theorem diagonal {V : ℝ} (hV : 0<V) (t ν : ℝ) :
    omegaRotorLine (0:Fin 3) 0 V t t ν=(‖wave V t ν‖^2:ℝ) := by
  rw [←contract hV,if_pos rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem wave_mass {V t : ℝ} (hV : 0<V) (ht : 0≤t) :
    (∫⁻ ν,‖wave V t ν‖ₑ^2)=ENNReal.ofReal (t/V) := by
  have i := (omega_rotor_line_integrable (0:Fin 3) 0 (V:=V) ht ht).norm
  have v := omega_rotor_line_covariance (0:Fin 3) 0 (V:=V) ht ht
  simp only [diagonal hV,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at i
  simp only [diagonal hV,if_true,min_self,integral_complex_ofReal,Complex.ofReal_inj] at v
  simp only [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
  rw [←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _=>sq_nonneg _),v]

end Rotor

end UV.OpticalMoment
