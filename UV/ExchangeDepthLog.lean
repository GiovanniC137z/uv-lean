import UV.ExchangeDepthCharts

/-! Fermion signs and the normalized g⁴ log coefficient. The subtraction uses two independent radial paths, whereas the direct term uses just one. -/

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
variable (M : Model) (B : SlabProbe M.T)

def secondHop (e b : ℝ) := sourced (single M B) 0 e b
def fourthHop (e b : ℝ) := sourced (retrace M B (orders M.T)) 0 e b -
  (sourced (quad M B false) 0 e b + sourced (quad M B true) 0 e b)

def logJet (j : ℕ) (e b : ℝ) :=
  sourced (retrace M B (orders M.T)) j e b -
    (sourced (quad M B false) j e b+sourced (quad M B true) j e b) -
    (1/2:ℂ) * sourced (independent (single M B)) j e b

def connected (e b : ℝ) := logJet M B 0 e b - logJet M B 0 e 0

theorem second_law (e b : ℝ) :
    secondHop M B e b=switchVacuum M.ht (pitch M) M.κ M.m M.ℓ e (b • B) := by
  unfold secondHop sourced switchVacuum switchResponse
  apply integral_congr_ae
  apply ae_of_all
  intro q
  have h : (single M B).l q=switchLinear M.ht (pitch M) q B := rfl
  simp only [switchEntry,switch_mark_prod,Finset.univ_eq_empty,Finset.prod_empty,map_smul,
    smul_eq_mul,entry,marksAt,pow_zero,mul_one,h]
  rfl

theorem split_direct (e b : ℝ) :
    let D := fun S => sourced (retrace M B S) 0 e b
    D (orders M.T)=D (apart M.T)+D (same M.T)+D (nested M.T) := by
  intro D
  have hi : Integrable (entry (retrace M B univ) 0 e b) (twinLaw M.ht (pitch M)) := by
    have i := entry_int _ (full_light _ (retrace_full M B univ)) 0 e b
    change Integrable _ ((twinLaw M.ht (pitch M)).restrict univ) at i
    rw [Measure.restrict_univ] at i
    exact i
  exact disjoint_orders M.ht (pitch M) hi

def orderPair (D : Set (Twin M.T) → ℂ) (Q : Bool → ℂ) (p h : Bool) :=
  if p=h then D (if p then nested M.T else same M.T) else Q p

theorem fourth_law (e b : ℝ) :
    let D := fun S => sourced (retrace M B S) 0 e b
    let Q := fun f => sourced (quad M B f) 0 e b
    fourthHop M B e b = D (apart M.T) +
      ∑ p : Bool,∑ h : Bool,sign p h * orderPair M D Q p h := by
  intro D Q
  have ds := split_direct M B e b
  change D (orders M.T)=_ at ds
  change D (orders M.T)-(Q false+Q true)=_
  rw [ds]
  simp [Fintype.sum_bool,sign,orderPair,D,Q]
  ring

theorem log_fourth (e b : ℝ) :
    logJet M B 0 e b = fourthHop M B e b - secondHop M B e b ^ 2 / 2 := by
  unfold logJet fourthHop secondHop
  rw [independent_square]
  ring

theorem bare_log_equations (e b : ℝ) :
    let A := secondHop M B e b
    let F := fourthHop M B e b
    let K := logJet M B 0 e b
    (∀ c : ℂ, 4*c+A*(2*A)=4*F ↔ c=K) ∧
      K+A^2/2=F ∧ connected M B e b =
        (F-A^2/2)-(fourthHop M B e 0-secondHop M B e 0^2/2) := by
  dsimp only [connected]
  rw [log_fourth,log_fourth]
  refine ⟨fun c => ⟨fun h => ?_,fun h => ?_⟩,by ring,rfl⟩
  · linear_combination h/4
  · linear_combination 4*h

end UV.BandExchange
