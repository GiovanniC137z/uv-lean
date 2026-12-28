import UV.ExchangeDepthPathValue
import UV.ExchangeDepthJetLimit
import UV.ExchangeDepthObstruction

/-! Bare fourth logarithm of the signed Wilson expectation. Restore the factor −e² before testing the response for finite Taylor data. -/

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
variable (M : Model) (B : SlabProbe M.T) (μ : Measure (Photon→ℝ))
  (θ : UnitAddCircle)

def pathLog (e b : ℝ) : ℂ :=
  fourHopPath M B μ θ e b -
    switchVacuum M.ht (pitch M) M.κ M.m M.ℓ e (b • B)^2/2

def sourceLog (e b : ℝ) : ℂ :=
  pathLog M B μ θ e b - pathLog M B μ θ e 0

def vacuum (x : ℝ) := (pathLog M (testWave M) μ θ (sqrt x) 0).re
def response (x : ℝ) := (deriv (deriv (sourceLog M (testWave M) μ θ (sqrt x))) 0).re

theorem path_log (hμ : common μ) (e b : ℝ) :
    pathLog M B μ θ e b=logJet M B 0 e b := by
  rw [pathLog,path_value M B μ θ e b hμ,←second_law M B e b,log_fourth]

theorem source_log (hμ : common μ) (e : ℝ) :
    sourceLog M B μ θ e=connected M B e := by
  funext b
  rw [sourceLog,path_log M B μ θ hμ,path_log M B μ θ hμ,connected]

theorem vacuum_value (hμ : common μ) (x : ℝ) (p : 0≤x) :
    vacuum M μ θ x=stripped M (testWave M) 0 x := by
  rw [vacuum,path_log M _ μ θ hμ,strip_zero,sq_sqrt p,Complex.ofReal_re]

theorem response_value (hμ : common μ) (x : ℝ) (p : 0≤x) :
    response M μ θ x= -(x*stripped M (testWave M) 2 x) := by
  rw [response,source_log M _ μ θ hμ,(response_coefficients M _ _).2,
    ←Complex.ofReal_pow,sq_sqrt p,←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.ofReal_re,neg_mul]

theorem strip_right (j : ℕ) : Tendsto (stripped M B j) (𝓝[>] 0) (𝓝 (stripped M B j 0)) :=
  ((jet_right _ (full_light _ (retrace_full M B (orders M.T))) j).sub
    ((jet_right _ (quad_light M B false) j).add (jet_right _ (quad_light M B true) j))).sub
      ((jet_right _ (full_light _ (lower_full M B)) j).const_mul (1/2:ℝ))

theorem vacuum_jet (hμ : common μ) : ¬Peano 55 (vacuum M μ θ) := by
  refine no_jet ((normalized_limit M (show Even (0:ℕ) from ⟨0,rfl⟩)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (fd_congr (vacuum_value M μ θ hμ) (show 0<a from ha) 55 le_rfl).symm

theorem response_jet (hμ : common μ) : ¬Peano 60 (response M μ θ) :=
  prefactor (n:=59) (response_value M μ θ hμ) (strip_right M (testWave M) 2)
    (normalized_limit M (show Even (2:ℕ) from ⟨1,rfl⟩))

end UV.BandExchange
