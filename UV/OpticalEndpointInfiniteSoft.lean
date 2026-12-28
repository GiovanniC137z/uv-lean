import UV.OpticalEndpointInfiniteEnd

/-! At small spatial momentum a rooted closed trace cancels a constant vector field. The remaining frequency square is integrable even when both photon ends are closed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

def gain (s : Bool) (k ν : ℝ) :=
  if s=true ∨ 1<k then 1 else min 1 (√(ν^2+k^2))
def scalarGain (s : Bool) (k : ℝ) := if s=true ∨ 1<k then 1 else k

theorem gain_nn (s : Bool) (k ν : ℝ) : 0≤gain s k ν := by
  unfold gain;split <;> positivity

theorem gain_le (s : Bool) (k ν : ℝ) : gain s k ν≤1 := by
  unfold gain;split;exact le_rfl;exact min_le_left _ _

theorem scalar_gain {k : ℝ} (p : 0<k) (a : k≤1) (s : Bool) :
    scalarGain s k/k=low s k := by cases s <;> simp [scalarGain,low,a.not_gt,p.ne']

theorem soft_square {k : ℝ} (p : 0<k) (a : k≤1) (s : Bool) (ν : ℝ) :
    (gain s k ν*twoBandFrequencyBound k ν)^2≤
      2*(twoBandFrequencyBound 1 ν)^2*low s k^2 := by
  rw [mul_pow,twoBand_frequency_bound_sq,twoBand_frequency_bound_sq]
  have h : 0<ν^2+k^2 := by positivity
  have f : 0<ν^2+1^2 := by positivity
  cases s
  · simp only [low,Bool.false_eq_true,if_false,one_pow,mul_one]
    let g := gain false k ν
    have d : g^2≤1 := pow_le_one₀ (gain_nn ..) (gain_le ..)
    have e : g^2≤ν^2+k^2 := by
      have b : g≤√(ν^2+k^2) := by simp [g,gain,a.not_gt]
      exact (pow_le_pow_left₀ (gain_nn ..) b 2).trans_eq (Real.sq_sqrt h.le)
    field_simp
    change g^2*_≤_
    nlinarith [mul_le_mul_of_nonneg_right d (sq_nonneg ν)]
  · simp only [low,if_true,gain,true_or,one_pow,one_mul]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ p.le a (n:=2)) (sq_nonneg ν)]

theorem frequency_mass {k : ℝ} (hk : 0<k) :
    (∫⁻ ν, ENNReal.ofReal (twoBandFrequencyBound k ν ^2))=ENNReal.ofReal (π/k) := by
  obtain ⟨i,e⟩:=twoBand_frequency_integral hk
  rw [←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _=>sq_nonneg _),e]

end ContinuousLoop

end UV.OpticalMoment
