import UV.ExchangeDepthLaw
import UV.ExchangeDepthJets

/-! Only the unmarked cost mass is needed for right continuity. The argument permits infinite higher moments. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] (P : ChartLaw Ω)

theorem jet_right (h : light P) (j : ℕ) :
    Tendsto (realJet P j) (𝓝[>] 0) (𝓝 (realJet P j 0)) := by
  let w := marksAt P j
  have b : ∀ᶠ x : ℝ in 𝓝[>] 0,0<x := self_mem_nhdsWithin
  unfold realJet lap
  apply tendsto_integral_filter_of_dominated_convergence (fun q=>‖w q‖)
  · exact .of_forall fun x => ((mark_meas P j).mul
      ((measurable_const.mul P.my).neg.exp)).aestronglyMeasurable
  · filter_upwards [b] with x hx
    apply ae_of_all
    intro q
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hx.le (P.py _))))
  · exact (h j).norm
  · apply ae_of_all
    intro q
    have c : Continuous (fun x : ℝ => marksAt P j q * exp (-(x*P.y q))) := by fun_prop
    exact (c.tendsto 0).mono_left nhdsWithin_le_nhds

end UV.BandExchange
