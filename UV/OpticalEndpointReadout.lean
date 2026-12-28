import UV.OpticalEndpointCoulomb
import UV.OpticalEndpointTransverse
import UV.OpticalEndpointMeasurable

/-! Joint measurability, including the moving limit of the temporal primitive. No differentiability of the radial history is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model

variable {cal : Bool} (M : Model cal) {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {s : Ω→ℝ} {z : Ω→Photon}

theorem eval_m (hp : Measurable p) (hs : Measurable s) :
    Measurable (fun u=> (p u).val (s u)) := by
  have h : Measurable (fun x : M.Path × ℝ => x.1.val x.2) :=
    (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable
  exact h.comp (hp.prodMk hs)

theorem wave_m {ν : Ω→ℝ} (hn : Measurable ν) (hs : Measurable s) :
    Measurable (fun u=>UV.openingFourierWave (ν u) (s u)) := by
  unfold UV.openingFourierWave
  exact Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp hn).mul
      (Complex.continuous_ofReal.measurable.comp hs)).mul_const Complex.I)

theorem waveNumber (hz : Measurable z) :
    Measurable (fun u=>‖M.momentum (z u).1‖) :=
  (measurable_of_countable (fun k=>‖M.momentum k‖)).comp hz.fst

theorem lineT_m (hz : Measurable z) : Measurable (fun u=>M.lineT (z u)) :=
  Measurable.ite ((measurableSet_singleton (0:Site)).preimage hz.fst) measurable_const
    ((hz.snd.pow_const (2:ℕ)).add ((M.waveNumber hz).pow_const (2:ℕ))).inv

theorem trans_m (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun u=>M.trans ((p u).val (s u)) (z u)) := by
  have e:=M.eval_m hp hs
  exact ((e.abs.pow_const (M.E.α/2)).mul (((M.width_meas.comp e).mul
    (M.waveNumber hz)).neg.exp)).mul (continuous_sqrt.measurable.comp (M.lineT_m hz))

theorem primitive_m (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun u=>M.primitive (p u) (s u) (z u)) := by
  unfold primitive scalarEnd intervalAmplitude
  apply Flow.moving_integral measurable_const hs
  have e:= M.eval_m (hp.comp (measurable_fst (β:=ℝ))) measurable_snd
  have b : Measurable (fun a : Ω×ℝ=>‖M.momentum (z a.1).1‖) :=
    (M.waveNumber hz).comp measurable_fst
  exact (Complex.continuous_ofReal.measurable.comp
    (((M.width_meas.comp e).neg.mul b).exp)).mul
      (wave_m (hz.snd.comp measurable_fst) measurable_snd)

theorem coulomb_m (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun u=>M.coulomb (p u) (s u) (z u)) :=
  Measurable.ite ((measurableSet_singleton (0:Site)).preimage hz.fst) measurable_const
    ((M.primitive_m hp hs hz).norm.div (M.waveNumber hz))

end Model

end UV.OpticalMoment
