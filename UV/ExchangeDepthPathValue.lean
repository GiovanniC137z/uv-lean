import UV.ExchangeDepthPhysical
import UV.ExchangeDepthLog

/-! Assemble the ordered Wilson expectation with the two independent species signs before extracting a coefficient. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped Classical
attribute [local instance] Real.fact_zero_lt_one
variable (M : Model) (B : SlabProbe M.T) (μ : Measure (Photon→ℝ))
  (θ : UnitAddCircle) (e b : ℝ)

def unpaired (q : Twin M.T) : ℂ :=
  if h : valid q then
    let d := pitch M
    let J := rays (pitch_pos M) (show 0<(2*π/pitch M)^3 from
      pow_pos (div_pos (by positivity) (pitch_pos M)) 3)
      (starts q) (lifts d q) (depths_pos q h) (timeOrder q)
    let A := legs M B (2*π/d) (directTime M q) (starts q) (lifts d q) (atHops q)
    wilsonRead μ J M.ℓ θ (dirWeight d M.κ M.m M.ℓ q) (bothGauss d q) e b A
  else 0

def exchanged (f : Bool) (q : Cross M.T) : ℂ :=
  if h : q∈ordered M.T then
    let u := fun i => (path q).property _ (times_valid h f i)
    let J := rays (pitch_pos M) (pow_pos M.hL 3)
      (startPoint q) (step M.L q) (u:=depth f q) u (crossTime f q)
    let A := legs M B M.L (boundedTime M.ht f q) (startPoint q) (step M.L q) (depth f q)
    wilsonRead μ J M.ℓ θ (crossedWeight M.L M.κ M.m M.ℓ f q) (crossedGauss M.L f q) e b A
  else 0

def wilsonD (S : Set (Twin M.T)) :=
  ∫ q in S,unpaired M B μ θ e b q ∂twinLaw M.ht (pitch M)
def wilsonQ (f : Bool) :=
  ∫ q,exchanged M B μ θ e b f q ∂crossLaw M.ht M.L

def fourHopPath :=
  wilsonD M B μ θ e b (apart M.T) +
    ∑ p : Bool,∑ h : Bool,sign p h * orderPair M (wilsonD M B μ θ e b) (wilsonQ M B μ θ e b) p h

theorem direct_path (hμ : common μ) (S : Set (Twin M.T)) :
    IntegrableOn (unpaired M B μ θ e b) S (twinLaw M.ht (pitch M)) ∧
    wilsonD M B μ θ e b S=sourced (retrace M B S) 0 e b := by
  have eq : unpaired M B μ θ e b =ᵐ[(twinLaw M.ht (pitch M)).restrict S]
      entry (retrace M B S) 0 e b := by
    filter_upwards [ae_restrict_of_ae (twin_valid M.ht (pitch M))] with q h
    rw [unpaired,dif_pos h]
    exact shared_direct M B S hμ θ e b h
  exact ⟨(entry_int _ (full_light _ (retrace_full M B S)) 0 e b).congr eq.symm,
    integral_congr_ae eq⟩

theorem exchange_path (hμ : common μ) (f : Bool) :
    Integrable (exchanged M B μ θ e b f) (crossLaw M.ht M.L) ∧
    wilsonQ M B μ θ e b f=sourced (quad M B f) 0 e b := by
  have eq : exchanged M B μ θ e b f =ᵐ[crossLaw M.ht M.L] entry (quad M B f) 0 e b := by
    filter_upwards [ae_restrict_mem (μ:=fullLaw M.ht M.L) (ordered_meas M.T)] with q h
    rw [exchanged,dif_pos h]
    exact shared_crossed M B hμ θ e b f h
  exact ⟨(entry_int _ (quad_light M B f) 0 e b).congr eq.symm,integral_congr_ae eq⟩

theorem path_value (hμ : common μ) :
    fourHopPath M B μ θ e b=fourthHop M B e b := by
  have d : wilsonD M B μ θ e b = fun S => sourced (retrace M B S) 0 e b :=
    funext fun S => (direct_path M B μ θ e b hμ S).2
  have k : wilsonQ M B μ θ e b = fun f => sourced (quad M B f) 0 e b :=
    funext fun f => (exchange_path M B μ θ e b hμ f).2
  rw [fourHopPath,d,k]
  exact (fourth_law M B e b).symm

end UV.BandExchange
