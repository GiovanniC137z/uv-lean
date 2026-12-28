import UV.ExchangeDepthBarePair
import UV.ExchangeDepthSliced
import UV.ExchangeDepthCharts

/-! The dyadic angular operators converge in the full ordered path integrals, including the overlapping two-pair interval and both permutations. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

attribute [local instance] Real.fact_zero_lt_one
variable (M : Model) (B : SlabProbe M.T) (e b : ℝ)

def rawTwin := unswitched (noAngle (pitch M) M.κ M.m) (twinCost (pitch M))
  (twinRead M.ht (pitch M) B) e b

def rawQuad (f : Bool) := unswitched (crossedWeight M.L M.κ M.m 0 f) (crossedCost M.L f)
  (crossedProbe M.ht M.L B f) e b

theorem count_direct (q : Twin T) (v : ℝ) : |pairCount q v|≤2 := by
  unfold pairCount
  rcases count_cases (left q) v with h|h <;>
    rcases count_cases (right q) v with g|g <;> norm_num [h,g]

def slicedD (S : Set (Twin M.T)) (n : ℕ) :=
  ∫ q in S,rawTwin M B e b q *
    (occupationFactor (fun r : Twin M.T => r.1.2) pairCount M.ℓ n q:ℂ) ∂twinLaw M.ht (pitch M)
def slicedQ (f : Bool) (n : ℕ) :=
  ∫ q,rawQuad M B e b f q *
    (occupationFactor path countCross M.ℓ n q:ℂ) ∂crossLaw M.ht M.L

theorem sliced_value {x y : ℂ} {v : ℕ→ℂ} (h : Tendsto v atTop (𝓝 x)) (e : x=y) :
    Tendsto v atTop (𝓝 y) := e ▸ h

theorem direct_slicing (S : Set (Twin M.T)) :
    Tendsto (slicedD M B e b S) atTop (𝓝 (sourced (retrace M B S) 0 e b)) := by
  have i : IntegrableOn (rawTwin M B e b) S (twinLaw M.ht (pitch M)) :=
    (no_clock_int (bare_envelope M.ht (pitch_pos M) M.hk M.hm) (twinCost_meas _)
      (twinRead_meas M.ht (pitch M) B) (twinCost_nn (pitch_pos M)) e b).integrableOn
  have t := sliced M.ht (p:=fun r : Twin M.T => r.1.2) measurable_fst.snd
    pairCount_meas count_direct M.ℓ i
  refine sliced_value t ?_
  unfold sourced
  apply integral_congr_ae
  apply ae_of_all
  intro q
  simp only [entry,marksAt,retrace,pow_zero,mul_one,dirWeight,rawTwin,unswitched,noAngle,
    bothAng,Complex.ofReal_mul]
  ring

theorem quad_slicing (f : Bool) :
    Tendsto (slicedQ M B e b f) atTop (𝓝 (sourced (quad M B f) 0 e b)) := by
  have h := crossed_probe_integrable M.ht M.hk M.hm M.hL 0 B f 0
  unfold crossedTerm at h
  simp only [pow_zero,mul_one] at h
  have i : Integrable (rawQuad M B e b f) (crossLaw M.ht M.L) :=
    no_clock_int h (crossedCost_meas _ f) (crossedProbe_meas M.ht M.L B f)
      (crossedCost_nn M.hL f) e b
  have t := sliced M.ht path_cont.measurable countCross_meas count_cap M.ℓ i
  refine sliced_value t ?_
  unfold sourced
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=fullLaw M.ht M.L) (ordered_meas M.T)] with q hq
  simp [entry,marksAt,quad,rawQuad,unswitched,crossedWeight,crossedAng_eq hq]
  ring

end UV.BandExchange
