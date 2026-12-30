import UV.MovingSeamMaxClipped

/-! A full maximal inequality for real deterministic C¹ weights, first with an arbitrary clipping level, then on the whole continuous slab. Neither cutoff nor weight derivative occurs in the final estimate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
variable (h : Weight M.T) (hφ : Small φ)

theorem clipped_maximal (P : Probe) (hs : 2 ≤ s) (hR : 0 ≤ R) (he : 0 < ε)
    (hc : Continuous P.H.f) (hσ : Small σ) (ha : P.agrees σ) :
    MomentLE (f.charged M.ht) s (fun p => min R (prefixMax M h P.H.f p))
      ((2:ℝ)^s * (2 * (ε^s + baseline f M σ s))) := by
  obtain ⟨C,δ,hC,hδ,hv⟩ := P.rates f M.ht hσ ha
  have hφ := test_small P.H
  have hd := drift_decay f M hφ hC (fun m => (hv m).2)
  refine MomentLE.liminf (pairCost f M h hφ R s) (cost_integrable f M h hφ hR hs)
    (pairCost_nn f M h hφ hR s) ?_ (fun m => outlay_estimate f M h hφ m hs he hR hσ
      (hv m).1 (hv m).2) ?_
  · filter_upwards [hd] with p hp
    exact dominated_prefix f M h hφ hR hs hc p hp
  simpa only [add_zero] using (((outlay_zero M.T hφ R s ε C hδ).const_add
    (ε^s + baseline f M σ s)).const_mul 2).const_mul ((2:ℝ)^s)

def prefixConstant (s : ℝ) := (2:ℝ)^s * 2 * Grid.principal s

theorem prefixConstant_pos (hs : 2 ≤ s) : 0 < prefixConstant s :=
  mul_pos (by positivity) (Grid.principal_pos hs)

theorem prefix_maximal (P : Probe) (hs : 2 ≤ s)
    (hc : Continuous P.H.f) (hσ : Small σ) (ha : P.agrees σ) :
    MomentLE (f.charged M.ht) s (prefixMax M h P.H.f)
      (prefixConstant s * (√M.T)^s * moment f.marginalLaw σ s) := by
  have hs' : 0 < s := by linarith
  refine MomentLE.trim (fun R hR => ?_) (prefixMax_m M h hc) hs'.le
  have ht := ((((tick_zero M.T).rpow_const (Or.inr hs'.le)).add_const (baseline f M σ s)).const_mul
    2).const_mul ((2:ℝ)^s)
  rw [Real.zero_rpow hs'.ne',zero_add,show (2:ℝ)^s * (2 * baseline f M σ s) =
    prefixConstant s * (√M.T)^s * moment f.marginalLaw σ s by unfold prefixConstant baseline;ring] at ht
  exact ge_of_tendsto (ENNReal.tendsto_ofReal ht) (Eventually.of_forall fun n =>
    clipped_maximal f M h P hs hR (tick_pos M.ht n) hc hσ ha)

end UV.MovingChargedDepth.Maximal
