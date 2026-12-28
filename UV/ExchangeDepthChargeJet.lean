import UV.ExchangeDepthFullLog

/-! A two-sided Taylor jet in e would induce a right jet of its symmetric part at x=e². This also tests the true response before its source prefactor is removed. -/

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

def twoSided : ℕ → (ℝ→ℝ) → Prop
  | 0,F => ContinuousAt F 0
  | n+1,F => ∃ G,twoSided n G ∧ ∀ e,F e=F 0+e*G e

def symmetrize (F : ℝ→ℝ) (x : ℝ) :=
  (F (sqrt x)+F (-sqrt x))/2

theorem even_jet {F : ℝ→ℝ} {n : ℕ} (h : twoSided (2*n) F) : Peano n (symmetrize F) := by
  induction n generalizing F with
  | zero =>
    have c : ContinuousAt F 0 := h
    have a : ContinuousAt (symmetrize F) 0 := by
      have p : ContinuousAt F (sqrt 0) := by rwa [sqrt_zero]
      have q : ContinuousAt F (-sqrt 0) := by rwa [sqrt_zero,neg_zero]
      exact ((p.comp continuous_sqrt.continuousAt).add
        (q.comp (f:=fun x=> -sqrt x) continuous_sqrt.neg.continuousAt)).div_const _
    exact a.continuousWithinAt
  | succ n ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨G,⟨H,t,q⟩,p⟩ := h
    refine ⟨_,ih t,fun x hx=>?_⟩
    unfold symmetrize
    rw [sqrt_zero,neg_zero,p (sqrt x),p (-sqrt x),q (sqrt x),q (-sqrt x)]
    linear_combination (H (sqrt x)/2+H (-sqrt x)/2) * Real.sq_sqrt hx

variable (M : Model) (μ : Measure (Photon→ℝ)) (θ : UnitAddCircle)

def electricVac (e : ℝ) := (pathLog M (testWave M) μ θ e 0).re
def electricResponse (e : ℝ) :=
  (deriv (deriv (sourceLog M (testWave M) μ θ e)) 0).re

theorem even_vacuum (hμ : common μ) :
    symmetrize (electricVac M μ θ)=vacuum M μ θ := by
  funext x
  unfold symmetrize electricVac vacuum
  rw [path_log M _ μ θ hμ,path_log M _ μ θ hμ,strip_zero,strip_zero,neg_sq]
  ring

theorem even_response (hμ : common μ) :
    symmetrize (electricResponse M μ θ)=response M μ θ := by
  funext x
  unfold symmetrize electricResponse response
  rw [source_log M _ μ θ hμ,source_log M _ μ θ hμ,
    (response_coefficients M _ _).2,(response_coefficients M _ _).2,neg_sq,
    Complex.ofReal_neg,neg_sq]
  ring

theorem charge_obstruction (hμ : common μ) :
    ¬twoSided 110 (electricVac M μ θ) ∧ ¬twoSided 120 (electricResponse M μ θ) := by
  constructor
  · intro h
    have t := even_jet (n:=55) h
    rw [even_vacuum M μ θ hμ] at t
    exact vacuum_jet M μ θ hμ t
  · intro h
    have t := even_jet (n:=60) h
    rw [even_response M μ θ hμ] at t
    exact response_jet M μ θ hμ t

end UV.BandExchange
