import UV.ExchangeDepthKernel

/-! The unreduced torus sum with four independent winding indices equals the single-winding chart for each real electric charge and source amplitude. -/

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

variable (M : Model) (B : SlabProbe M.T) (f : Bool) (q : Cross M.T)

theorem kernel_bound (hq : q∈ordered M.T) (e b : ℝ) (v : QuadEdge) :
    ‖liftKernel M B f q e b v‖ ≤ envelope M.κ (depth f q) v := by
  have p : 0≤liftY M f q v := add_nonneg (maxwell_nn (pow_pos M.hL 3) ..)
    (gaussAction_nn _ (pow_pos M.hL 3) ..)
  have a : 0≤massTime q := by
    unfold massTime
    linarith only [hq.2.1 0,hq.2.1 1,hq.2.1 2]
  have y : 0≤crossedAng q := by rw [crossedAng_eq hq]; exact ang_nn ..
  have w : 0≤envelope M.κ (depth f q) v := Finset.prod_nonneg fun _ _=>heat_nn ..
  have r : 0≤liftPay M f q v := mul_nonneg (mul_nonneg (exp_nonneg _) (exp_nonneg _)) w
  rw [liftKernel,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg r,Real.norm_of_nonneg (exp_pos _).le]
  apply le_trans (mul_le_of_le_one_right r (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) p))))
  apply mul_le_of_le_one_left w
  have m := M.hm
  rw [←exp_add,exp_le_one_iff]
  exact add_nonpos (neg_nonpos.mpr (by positivity)) (neg_nonpos.mpr (by positivity))

theorem projected_lifts (L : ℝ) (p : Cross T) (w : OrderedHopWinding) (z : ExchangeShape) :
    (fun i : Fin 3 => freeTurn L w z i.castSucc)=z ∧
    step L (replaceLifts p w z)=freeTurn L w z := by
  refine ⟨?_,(free_edges L (replaceLifts p w z)).symm⟩
  funext i
  fin_cases i <;> rfl

theorem matches_lifts (e b : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :
    liftKernel M B f q e b (freeTurn M.L w z) =
      entry (quad M B f) 0 e b (replaceLifts q w z) := by
  have h : partialPath q (freeTurn M.L w z)=replaceLifts q 0 z := by
    unfold partialPath
    rw [(projected_lifts M.L q w z).1]
  simp only [entry,marksAt,pow_zero,mul_one,quad,liftKernel,liftY,liftPay,liftProbe,
    crossedWeight,crossedCost,crossedPhoton,crossedProbe,spatial,envelope,heat,
    (projected_lifts M.L q w z).2,h]
  rfl

theorem four_vertices (hq : q∈ordered M.T) (hu : ∀ i,depth f q i∈Ioc (0:ℝ) 1) (e b : ℝ) :
    (∫ v in orderedHopSpatialCell M.L 3,∑' k : Fin 4→OrderedHopWinding,
      liftKernel M B f q e b (turn (fun i => orderedHopSpatialIncrements 0
        (twoBandRawDifferences (base q) v) i + orderedHopLattice M.L (k i)))) =
      ∑' w,∫ z,entry (quad M B f) 0 e b (replaceLifts q w z) := by
  rw [vertex_unfold M.hk M.hL hu (base q) _ (kernel_meas M B f q e b) (kernel_bound M B f q hq e b)]
  exact tsum_congr fun w => integral_congr_ae (.of_forall fun z => matches_lifts M B f q e b w z)

end UV.BandExchange
