import UV.LocalNormalFrame
import UV.MagneticConversionParseval
import UV.ContinueTwoBandFourier
import UV.Subordination

/-! A real compact packet and its physical transform. The momentum law is d³k/(2π)³. No variance normalization is used for Plancherel. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

structure Packet (h : S → ℝ) : Prop where
  regular : ContDiff ℝ ∞ h
  compact : HasCompactSupport h

def hat (h : S → ℝ) := physicalFourierIntegral (fun x => (h x:ℂ))

theorem osc_plus (k x y : S) : osc k (x+y) = osc k x * osc k y := by
  rw [osc,inner_add_right,phase_add]
  rfl

theorem osc_minus (k x : S) : osc k (-x) = conj (osc k x) := by
  rw [osc,inner_neg_right,osc,phase,phase,←Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  congr 1
  ring

theorem hat_eq (h : S → ℝ) (k : S) : hat h k = ∫ y, osc k (-y) * (h y:ℂ) := by
  simp only [hat,physicalFourierIntegral,osc,phase,inner_neg_right,
    real_inner_comm k,Complex.ofReal_neg]

theorem hat_star (h : S → ℝ) (k : S) : conj (hat h k) = ∫ y, osc k y * (h y:ℂ) := by
  rw [hat_eq,←integral_conj]
  simp only [osc_minus,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]

namespace Packet
variable (H : Packet h)
include H

theorem int : Integrable h := H.regular.continuous.integrable_of_hasCompactSupport H.compact

def schwartz (H : Packet h) : 𝓢(S,ℂ) :=
  (H.compact.comp_left (g:=Complex.ofReal) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp H.regular)

theorem hat_L2 : MemLp (hat h) 2 mom :=
  (Lp.memLp _).ae_eq (physicalFourier_schwartz_ae H.schwartz)

theorem square_int : Integrable (fun k => ‖hat h k‖^2) mom :=
  H.hat_L2.integrable_norm_pow (p:=2) (by decide)

theorem plancherel : (∫ k, ‖hat h k‖^2 ∂mom) = ∫ x, h x ^ 2 := by
  let g := H.schwartz
  calc
    _ = ‖physicalFourier (g.toLp 2 volume)‖^2 := by
      rw [Free.lp_sq]
      exact integral_congr_ae ((physicalFourier_schwartz_ae g).symm.mono fun _ he =>
        congrArg (fun z:ℂ => ‖z‖^2) he)
    _ = _ := by
      rw [LinearIsometryEquiv.norm_map,Free.lp_sq]
      apply integral_congr_ae
      filter_upwards [g.coeFn_toLp 2 volume] with x eq
      rw [eq,show g x = (h x:ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,sq_abs]

theorem hat_cont : Continuous (hat h) := by
  simp_rw [show hat h = _ from funext (hat_eq h)]
  refine continuous_of_dominated (bound:=fun x => ‖h x‖) (fun k => ?_)
    (fun k => .of_forall fun x => by simp) H.int.norm (.of_forall fun x => ?_)
  · have a := H.regular.continuous
    exact (show Continuous (fun x => osc k (-x) * (h x:ℂ)) by unfold osc phase; fun_prop).aestronglyMeasurable
  unfold osc phase
  fun_prop

end Packet

end UV.LocalNormal.Spectrum
