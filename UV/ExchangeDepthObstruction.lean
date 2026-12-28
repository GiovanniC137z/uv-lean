import UV.ExchangeDepthResponse

/-! The real subtracted fourth log has unbounded signed differences at both critical orders. This argument does not subtract two divergent integrals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable (M : Model) (B : SlabProbe M.T)

theorem direct_limit (n j : ℕ) :
    let D := retrace M B (orders M.T)
    Tendsto (fun a => fd a (realJet D j) n 0) (𝓝[>] 0) (𝓝 (mass D n j)) :=
  regular _ (retrace_full M B _) n j

theorem disconnected_limit (n j : ℕ) :
    let P := independent (single M B)
    Tendsto (fun a => fd a (realJet P j) n 0) (𝓝[>] 0) (𝓝 (mass P n j)) :=
  regular _ (lower_full M B) n j

theorem crossed_limit (f : Bool) {j : ℕ} (hj : Even j) :
    Tendsto (fun a => fd a (realJet (quad M (testWave M) f) j) (critical j) 0) (𝓝[>] 0) atTop :=
  divergent _ (quad_light M _ f) _ hj (quad_infinite M f j)

theorem normalized_limit {j : ℕ} (hj : Even j) :
    Tendsto (fun a => fd a (stripped M (testWave M) j) (critical j) 0) (𝓝[>] 0) atBot := by
  let B := testWave M
  let n := critical j
  let D := retrace M B (orders M.T)
  let S := independent (single M B)
  let A := mass D n j
  let C := mass S n j
  have d : Tendsto (fun a => fd a (realJet D j) n 0) (𝓝[>] 0) (𝓝 A) := direct_limit M B n j
  have p : Tendsto (fun a => fd a (realJet S j) n 0) (𝓝[>] 0) (𝓝 C) := disconnected_limit M B n j
  apply tendsto_atBot.mpr
  intro r
  filter_upwards [d.eventually (gt_mem_nhds (show A<A+1 by linarith)),
    p.eventually (lt_mem_nhds (show C-1<C by linarith)),
    (crossed_limit M false hj).eventually (eventually_ge_atTop (A+2-C/2-r)),
    (crossed_limit M true hj).eventually (eventually_ge_atTop 0)] with a hd hp hu hv
  change fd a (realJet D j) n 0 < A+1 at hd
  change C-1 < fd a (realJet S j) n 0 at hp
  unfold stripped
  rw [fd_sub,fd_sub,fd_sum,fd_scale]
  linarith only [hd,hp,hu,hv]

def vacuumDifference (a : ℝ) :=
  -fd a (stripped M (testWave M) 0) 55 0 / (Nat.factorial 55:ℝ)
def responseDifference (a : ℝ) :=
  fd a (stripped M (testWave M) 2) 59 0 / (Nat.factorial 59:ℝ)

theorem vacuum_order : Tendsto (vacuumDifference M) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro b
  have p : 0<(Nat.factorial 55:ℝ) := by positivity
  filter_upwards [(normalized_limit M (show Even (0:ℕ) from ⟨0,rfl⟩)).eventually
    (eventually_le_atBot (-(b*(Nat.factorial 55:ℝ))))] with a h
  apply (le_div_iff₀ p).mpr
  simpa only [neg_neg] using neg_le_neg h

theorem response_order : Tendsto (responseDifference M) (𝓝[>] 0) atBot := by
  apply tendsto_atBot.mpr
  intro b
  have p : 0<(Nat.factorial 59:ℝ) := by positivity
  filter_upwards [(normalized_limit M (show Even (2:ℕ) from ⟨1,rfl⟩)).eventually
    (eventually_le_atBot (b*(Nat.factorial 59:ℝ)))] with a h
  exact (div_le_iff₀ p).mpr h

end UV.BandExchange
