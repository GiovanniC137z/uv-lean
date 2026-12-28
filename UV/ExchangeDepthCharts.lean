import UV.ExchangeDepthInsertions
import UV.ExchangeDepthChronology
import UV.ExchangeDepthDirect
import UV.ExchangeDepthCrossMass
import UV.ExchangeDepthDivergence

/-! The complete two-hop law, the shared-path direct histories and the two distinguishable exchanges. -/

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

structure Model where
  T : ℝ
  L : ℝ
  κ : ℝ
  m : ℝ
  ℓ : ℤ
  ht : 0<T
  hL : 0<L
  hk : 0<κ
  hm : 0<m
  hl : ℓ≠0

variable (M : Model)

def pitch := 2*π/M.L
theorem pitch_pos : 0<pitch M := div_pos (by positivity) M.hL
theorem cell_size : 2*π/pitch M=M.L := by
  have p := M.hL
  unfold pitch
  field_simp

variable (B : SlabProbe M.T)
def single : ChartLaw (ReturnHistory M.T) where
  μ := returnLaw M.ht (pitch M) M.κ M.m
  w := switchKill M.ℓ
  y := returnCost (pitch M)
  l := pairRead M.ht (pitch M) B
  mw := switch_kill_meas _
  my := (return_cost_data (pitch_pos M)).1
  ml := pairRead_meas M.ht (pitch M) B
  pw _ := exp_nonneg _
  py := (return_cost_data (pitch_pos M)).2

instance single_sf : SFinite (single M B).μ := by
  haveI := neutral_continuous_radial_probability M.ht
  change SFinite (returnLaw M.ht (pitch M) M.κ M.m)
  unfold returnLaw returnBase
  infer_instance

def retrace (S : Set (Twin M.T)) : ChartLaw (Twin M.T) where
  μ := (twinLaw M.ht (pitch M)).restrict S
  w := dirWeight (pitch M) M.κ M.m M.ℓ
  y := twinCost (pitch M)
  l := twinRead M.ht (pitch M) B
  mw := dirWeight_meas (pitch M) M.κ M.m M.ℓ
  my := twinCost_meas _
  ml := twinRead_meas M.ht (pitch M) B
  pw := dirWeight_nn _ _ _ _
  py := twinCost_nn (pitch_pos M)

def quad (f : Bool) : ChartLaw (Cross M.T) where
  μ := crossLaw M.ht M.L
  w := crossedWeight M.L M.κ M.m M.ℓ f
  y := crossedCost M.L f
  l := crossedProbe M.ht M.L B f
  mw := crossedWeight_meas M.L M.κ M.m M.ℓ f
  my := crossedCost_meas M.L f
  ml := crossedProbe_meas M.ht M.L B f
  pw := crossedWeight_nn _ _ _ _ _
  py := crossedCost_nn M.hL f

theorem single_full : full (single M B) := by
  intro n j
  have h := switched_moments M.ht (pitch_pos M) M.hk M.hm M.hl n (fun _:Fin j => B)
  simp only [switch_mark_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  apply Integrable.congr h
  apply ae_of_all
  intro q
  change switchKill _ q * returnCost _ q ^ n * switchLinear M.ht (pitch M) q B ^ j =
    switchKill _ q * pairRead M.ht (pitch M) B q^j * returnCost _ q^n
  rw [show pairRead M.ht (pitch M) B q = switchLinear M.ht (pitch M) q B from rfl]
  ring

theorem lower_full : full (independent (single M B)) := independent_full _ (single_full M B)

theorem retrace_full (S : Set (Twin M.T)) : full (retrace M B S) := by
  intro n j
  apply Integrable.congr (direct_restrict M.ht (pitch_pos M) M.hk M.hm M.hl B n j S)
  apply ae_of_all
  intro q
  simp only [dirTerm,bare,marksAt,retrace]
  ring

theorem quad_light (f : Bool) : light (quad M B f) := by
  intro j
  have i := crossed_probe_integrable M.ht M.hk M.hm M.hL M.ℓ B f j
  unfold crossedTerm at i
  unfold marksAt
  simpa only [quad,pow_zero,mul_one] using i

def testWave : SlabProbe M.T := exchangeSineProbe M.L M.T

theorem quad_bare (f : Bool) (j : ℕ) (q : Cross M.T) :
    ENNReal.ofReal (bare (quad M (testWave M) f) (critical j) j q)=
      marked M.ht M.L M.κ M.m M.ℓ j f q := by
  unfold marked crossedTerm
  simp only [bare,marksAt,quad,testWave]
  congr 1
  ring

theorem quad_infinite (f : Bool) (j : ℕ) :
    absMass (quad M (testWave M) f) (critical j) j=⊤ := by
  obtain ⟨_,_,_,_,h⟩ := crossed_diverges M.ht M.hL M.hk M.hm M.ℓ j
  unfold absMass
  simp_rw [quad_bare]
  exact (h f).2.2

end UV.BandExchange
