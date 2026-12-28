import UV.ExchangeDepthFourFields
import UV.ExchangeDepthReturnPhase

/-! The combined four-current has its physical half-variance and is controlled even when two charged intervals overlap. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def pairPhoton (d : ℝ) (q : Twin T) :=
  exchangeHalfVariance d ((2*π/d)^3) (starts q) (lifts d q) (atHops q) (timeOrder q)

theorem pairPhoton_meas (d : ℝ) : Measurable (@pairPhoton T d) := by
  have ms : Measurable (starts (T:=T)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [starts] <;> fun_prop
  have mz : Measurable (lifts (T:=T) d) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [lifts] <;> fun_prop
  have mu : Measurable (atHops (T:=T)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [atHops] <;> fun_prop
  have mt : Measurable (timeOrder (T:=T)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [timeOrder] <;> fun_prop
  exact meas_maxwell d _ (x:=starts) (z:=lifts d) (u:=atHops) (t:=timeOrder)
    (fun i => (measurable_pi_apply i).comp ms) (fun i => (measurable_pi_apply i).comp mz)
    (fun i => (measurable_pi_apply i).comp mu) (fun i => (measurable_pi_apply i).comp mt)

def valid (q : Twin T) := onSlab (left q) ∧ onSlab (right q)

theorem depths_pos (q : Twin T) (hq : valid q) (i : Fin 4) : 0<atHops q i := by
  obtain ⟨s₀,t₀⟩ := switch_times hq.1
  obtain ⟨s₁,t₁⟩ := switch_times hq.2
  fin_cases i
  · exact (left q).1.2.property _ s₀
  · exact (left q).1.2.property _ t₀
  · exact (right q).1.2.property _ s₁
  · exact (right q).1.2.property _ t₁

theorem pair_photon_bound (hd : 0<d) (q : Twin T) (hq : valid q) :
    Integrable (directSpec d q) spectralMeasure ∧
    (∫ a,directSpec d q a ∂spectralMeasure)/(2*(2*π/d)^3)=pairPhoton d q ∧
    pairPhoton d q ≤ 2*(returnPhoton d (left q)+returnPhoton d (right q)) := by
  obtain ⟨i,_,e⟩ := exchange_frequency_mass hd
    (show 0<Finset.univ.inf' Finset.univ_nonempty (atHops q) from
      (Finset.lt_inf'_iff ..).mpr fun j _ => depths_pos q hq j)
    (starts q) (lifts d q) (atHops q) (timeOrder q)
    (fun j => Finset.inf'_le _ (Finset.mem_univ j))
  have eqn : (∫ a,directSpec d q a ∂spectralMeasure)/(2*(2*π/d)^3)=pairPhoton d q :=
    congrArg (· / (2*(2*π/d)^3)) e
  refine ⟨i,eqn,?_⟩
  obtain ⟨j₀,h₀⟩ := pair_integral hd (left q) hq.1
  obtain ⟨j₁,h₁⟩ := pair_integral hd (right q) hq.2
  have v : 0<2*(2*π/d)^3 := by positivity
  have h := integral_mono (show Integrable (directSpec d q) spectralMeasure from i)
    ((j₀.add j₁).const_mul 2) (spectral_split d q)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add j₀ j₁] at h
  rw [←eqn,←h₀,←h₁]
  exact (div_le_div_of_nonneg_right h v.le).trans_eq (by ring)

end UV.BandExchange
