import UV.OpticalEndpointInfiniteWave

/-! Bounded scalar coefficients left after routing the time-depth and spatial differences. The inverse gain is used only off the omitted harmonic. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

def correction (a k t ν : ℝ) :=
  (measured a k t ν-1)/measured a k t ν/(gain false k ν:ℂ)

def fraction (k ν : ℝ) := k/gain false k ν

theorem fraction_le {k : ℝ} (h : 0<k) (b : k≤1) (ν : ℝ) :
    |fraction k ν|≤1 := by
  have z := h.trans_le (soft_k b ν)
  rw [fraction,abs_of_pos (div_pos h z)]
  exact (div_le_one z).mpr (soft_k b ν)

theorem correction_le {a k t : ℝ} (ha : 0≤a) (hk : 0<k) (ht : 0≤t)
    (b : k≤1) (ν : ℝ) :
    ‖correction a k t ν‖≤(2+a+t)*exp a := by
  have g := hk.trans_le (soft_k b ν)
  rw [correction,norm_div,Complex.norm_real,Real.norm_of_nonneg g.le,norm_div,
    measured_norm]
  have j := small_difference ha hk.le ht b ν
  rw [exp_neg,div_inv_eq_mul]
  refine (div_le_iff₀ g).mpr ?_
  calc
    _ ≤ ((2+a+t)*gain false k ν)*exp a := mul_le_mul j
      (exp_le_exp.mpr (mul_le_of_le_one_right ha b)) (exp_nonneg _)
      (mul_nonneg (by positivity) g.le)
    _ = _ := by ring

theorem correction_m {Ω : Type} [MeasurableSpace Ω] {a k t ν : Ω→ℝ}
    (ha : Measurable a) (hk : Measurable k) (ht : Measurable t) (hn : Measurable ν) :
    Measurable (fun x=>correction (a x) (k x) (t x) (ν x)) := by
  have m:= (Complex.measurable_ofReal.comp (ha.mul hk).neg.exp).mul (Model.wave_m hn ht)
  have g : Measurable (fun x=>gain false (k x) (ν x)) := by
    simp only [gain,Bool.false_eq_true,false_or]
    exact Measurable.ite (measurableSet_lt measurable_const hk) measurable_const
      (measurable_const.min (continuous_sqrt.measurable.comp
        ((hn.pow_const (2:ℕ)).add (hk.pow_const (2:ℕ)))))
  exact ((m.sub_const 1).div m).div (Complex.measurable_ofReal.comp g)

end ContinuousLoop

end UV.OpticalMoment
