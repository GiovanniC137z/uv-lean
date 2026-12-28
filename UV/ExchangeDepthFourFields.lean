import UV.ExchangeVariance
import UV.ExchangeCoulomb
import UV.ClosedFinishCost

/-! Jointly measurable full transverse and Gauss actions on arbitrary four-link data. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.current_measurable from UV.ClosedFinishCost
open private UV.ClosedReturn.freq_nonneg from UV.ExchangeVariance
open UV.MovingChargedDepth

variable {Ω : Type*} [MeasurableSpace Ω]

theorem maxwell_nn {V : ℝ} (hV : 0<V) (d : ℝ) (x z : Fin 4→Spatial) (u t : Fin 4→ℝ) :
    0≤exchangeHalfVariance d V x z u t :=
  div_nonneg (tsum_nonneg fun k => integral_nonneg (UV.ClosedReturn.freq_nonneg _ _ _ _ _ k)) (by positivity)

theorem meas_maxwell (d V : ℝ) {x z : Ω → Fin 4 → Spatial} {u t : Ω → Fin 4 → ℝ}
    (mx : ∀ i, Measurable fun q => x q i) (mz : ∀ i, Measurable fun q => z q i)
    (mu : ∀ i, Measurable fun q => u q i) (mt : ∀ i, Measurable fun q => t q i) :
    Measurable (fun q => exchangeHalfVariance d V (x q) (z q) (u q) (t q)) := by
  let f (k) (q : Ω) := ∫ ν,exchangeFrequency d (x q) (z q) (u q) (t q) k ν
  have nn (k) (q : Ω) : 0≤f k q := integral_nonneg (UV.ClosedReturn.freq_nonneg _ _ _ _ _ k)
  have m (k) : Measurable (f k) := by
    have h : Measurable (fun p : Ω × ℝ =>
        exchangeFrequency d (x p.1) (z p.1) (u p.1) (t p.1) k p.2) := by
      dsimp only [exchangeFrequency,exchangeCurrent]
      split
      · exact measurable_const
      · apply Measurable.div_const
        apply Measurable.mul _ (by fun_prop)
        apply Measurable.pow_const
        apply Measurable.norm
        apply Finset.measurable_sum
        intro i _
        exact UV.ClosedReturn.current_measurable _ ((mx i).comp measurable_fst) ((mz i).comp measurable_fst)
          ((mu i).comp measurable_fst) ((mt i).comp measurable_fst) measurable_snd
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  apply Measurable.div_const
  convert (Measurable.ennreal_tsum (fun k => (m k).ennreal_ofReal)).ennreal_toReal using 1
  funext q
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => (ENNReal.toReal_ofReal (nn k q)).symm

theorem gauss_mode_nn (δ : Fin 3→ℝ) (r : ℝ) (x z : Fin 2→Spatial) (k : OrderedHopWinding) :
    0≤exchangeGaussMode δ r x z k := by unfold exchangeGaussMode; split <;> positivity

theorem gauss_nn {V : ℝ} (hV : 0<V) (δ : Fin 3→ℝ) (r : ℝ) (x z : Fin 2→Spatial) :
    0≤exchangeGaussEnergy δ V r x z :=
  div_nonneg (tsum_nonneg (gauss_mode_nn δ r x z)) hV.le

theorem meas_gauss (δ : Fin 3→ℝ) (V : ℝ) {X : Ω→ℝ}
    {x z : Ω→Fin 2→Spatial} (mX : Measurable X)
    (mx : ∀ i,Measurable fun t => x t i) (mz : ∀ i,Measurable fun t => z t i) :
    Measurable (fun t => exchangeGaussEnergy δ V (X t) (x t) (z t)) := by
  have m (k) : Measurable (fun t => exchangeGaussMode δ (X t) (x t) (z t) k) := by
    by_cases hk : k=0 <;> simp only [exchangeGaussMode,hk,if_true,if_false,pairCharge,twoBandDisplacementWave] <;> fun_prop
  apply Measurable.div_const
  have ms := (Measurable.ennreal_tsum (fun k => (m k).ennreal_ofReal)).ennreal_toReal
  convert ms using 1
  funext t
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => (ENNReal.toReal_ofReal (gauss_mode_nn ..)).symm

end UV.BandExchange
