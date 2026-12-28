import UV.ExchangeDepthTwin
import UV.ExchangeVariance

/-! Keep the absolute time phases when adding two pairs. Translation cancels only inside a single squared norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

abbrev Mode := OrderedHopWinding × ℝ
def spectralMeasure : Measure Mode := Measure.count.prod volume

def pairSpec (d : ℝ) (q : ReturnHistory T) (a : Mode) :=
  pairCurrentSpectrum (fun _ => d) (firstR q) (lastR q) 0
    (q.1.1.2-q.1.1.1) q.2.2.1 (firstLift q) (lastLift d q) a.1 a.2 / (2*π)

def linkPair (d : ℝ) (q : ReturnHistory T) (p : Spatial) (ν : ℝ) :=
  chordCurrent p q.2.2.1 (firstLift q) (firstR q) q.1.1.1 ν +
    chordCurrent p (q.2.2.1+firstLift q) (lastLift d q) (lastR q) q.1.1.2 ν

theorem phase (p x z : Spatial) (r s t ν : ℝ) :
    chordCurrent p x z r t ν = Complex.exp ((ν*s:ℝ)*Complex.I) • chordCurrent p x z r (t-s) ν := by
  unfold chordCurrent
  rw [smul_smul]
  congr 1
  have e : Complex.exp ((ν*s:ℝ)*Complex.I)*Complex.exp ((ν*(t-s):ℝ)*Complex.I)=
      Complex.exp ((ν*t:ℝ)*Complex.I) := by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [←e]
  ring

theorem pair_translate (d : ℝ) (q : ReturnHistory T) (a : Mode) :
    let p := orderedTorusMomentum (fun _ => d) a.1
    pairSpec d q a = (if a.1=0 then 0 else ‖linkPair d q p a.2‖^2 *
      (a.2^2+‖p‖^2)⁻¹)/(2*π) := by
  intro p
  unfold pairSpec pairCurrentSpectrum linkPair
  rw [phase p _ _ _ q.1.1.1 q.1.1.1,phase p _ _ _ q.1.1.1 q.1.1.2,
    sub_self,←smul_add,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]

def onSlab (q : ReturnHistory T) := q.1.1∈returnTimes T

theorem pair_integral (hd : 0<d) (q : ReturnHistory T) (h : onSlab q) :
    Integrable (pairSpec d q) spectralMeasure ∧
      (∫ a,pairSpec d q a ∂spectralMeasure)/(2*(2*π/d)^3)=returnPhoton d q := by
  obtain ⟨hs,ht⟩ := switch_times h
  obtain ⟨i,e⟩ := pair_spectrum_integrable hd (q.1.2.property _ hs) (q.1.2.property _ ht)
    0 (q.1.1.2-q.1.1.1) q.2.2.1 (firstLift q) (lastLift d q)
  exact ⟨i,congrArg (· / (2*(2*π/d)^3)) e⟩

def starts (q : Twin T) : Fin 4 → Spatial :=
  ![(left q).2.2.1,(left q).2.2.1+firstLift (left q),
    (right q).2.2.1,(right q).2.2.1+firstLift (right q)]

def lifts (d : ℝ) (q : Twin T) : Fin 4 → Spatial :=
  ![firstLift (left q),lastLift d (left q),firstLift (right q),lastLift d (right q)]

def atHops (q : Twin T) : Fin 4 → ℝ :=
  ![firstR (left q),lastR (left q),firstR (right q),lastR (right q)]

def timeOrder (q : Twin T) : Fin 4 → ℝ :=
  ![(left q).1.1.1,(left q).1.1.2,(right q).1.1.1,(right q).1.1.2]

def directSpec (d : ℝ) (q : Twin T) (a : Mode) :=
  exchangeFrequency d (starts q) (lifts d q) (atHops q) (timeOrder q) a.1 a.2

theorem spectral_split (d : ℝ) (q : Twin T) (a : Mode) :
    directSpec d q a ≤ 2*(pairSpec d (left q) a+pairSpec d (right q) a) := by
  let p := orderedTorusMomentum (fun _ => d) a.1
  let x := linkPair d (left q) p a.2
  let y := linkPair d (right q) p a.2
  have e : exchangeCurrent p (starts q) (lifts d q) (atHops q) (timeOrder q) a.2=x+y := by
    rw [exchangeCurrent,Fin.sum_univ_four]
    rw [add_assoc]
    rfl
  rw [pair_translate,pair_translate]
  by_cases ha : a.1=0
  · simp [directSpec,exchangeFrequency,ha]
  simp only [directSpec,exchangeFrequency,if_neg ha]
  rw [e]
  change ‖x+y‖^2*(a.2^2+‖p‖^2)⁻¹/(2*π) ≤
    2*(‖x‖^2*(a.2^2+‖p‖^2)⁻¹/(2*π)+‖y‖^2*(a.2^2+‖p‖^2)⁻¹/(2*π))
  have b : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,sq_nonneg (‖x‖-‖y‖)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b
    (show 0≤(a.2^2+‖p‖^2)⁻¹ by positivity)) (by positivity : (0:ℝ)≤2*π)).trans_eq (by ring)

end UV.BandExchange
