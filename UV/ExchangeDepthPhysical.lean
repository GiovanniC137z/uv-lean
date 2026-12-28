import UV.ExchangeDepthWilson
import UV.ExchangeDepthCharts

/-! Sourced position contractions on each ordered chart agree with the integrands differentiated in the fourth logarithm. -/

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

def legs (L : ℝ) (s : Fin 4→Icc (0:ℝ) M.T) (x z : Fin 4→Spatial) (u : Fin 4→ℝ) :=
  fun i => probeChord L B (s i) (u i) (x i) (z i)

def directTime (q : Twin M.T) (i : Fin 4) := projIcc 0 M.T M.ht.le (timeOrder q i)

theorem direct_probe (q : Twin M.T) :
    ∑ i,legs M B (2*π/pitch M) (directTime M q) (starts q) (lifts (pitch M) q) (atHops q) i =
      twinRead M.ht (pitch M) B q := by
  rw [Fin.sum_univ_four,add_assoc]
  rfl

variable {μ : Measure (Photon→ℝ)}

theorem shared_direct (S : Set (Twin M.T)) (hμ : common μ) (θ : UnitAddCircle) (e b : ℝ)
    {q : Twin M.T} (h : valid q) :
    let d := pitch M
    let J := rays (pitch_pos M) (show 0<(2*π/pitch M)^3 from
      pow_pos (div_pos (by positivity) (pitch_pos M)) 3)
      (starts q) (lifts d q) (depths_pos q h) (timeOrder q)
    let A := legs M B (2*π/d) (directTime M q) (starts q) (lifts d q) (atHops q)
    wilsonRead μ J M.ℓ θ (dirWeight d M.κ M.m M.ℓ q) (bothGauss d q) e b A =
      entry (retrace M B S) 0 e b q := by
  dsimp only
  rw [four_link hμ,direct_probe]
  simp only [entry,marksAt,pow_zero,mul_one]
  rfl

theorem shared_crossed (hμ : common μ) (θ : UnitAddCircle) (e b : ℝ) (f : Bool)
    {q : Cross M.T} (h : q∈ordered M.T) :
    let u := fun i => (path q).property _ (times_valid h f i)
    let J := rays (pitch_pos M) (pow_pos M.hL 3)
      (startPoint q) (step M.L q) (u:=depth f q) u (crossTime f q)
    let A := legs M B M.L (boundedTime M.ht f q) (startPoint q) (step M.L q) (depth f q)
    wilsonRead μ J M.ℓ θ (crossedWeight M.L M.κ M.m M.ℓ f q) (crossedGauss M.L f q) e b A =
      entry (quad M B f) 0 e b q := by
  dsimp only
  rw [four_link hμ]
  simp only [entry,marksAt,pow_zero,mul_one]
  rfl

theorem direct_heat (q : Twin M.T) (h : valid q) :
    let δ := pitch M
    let u := atHops q
    let τ := timeOrder q
    dirWeight δ M.κ M.m M.ℓ q =
      exp (-(2*M.m*((τ 1-τ 0)+(τ 3-τ 2)))) * exp (-((M.ℓ:ℝ)^2 * bothAng q)) *
        (sqrt (u 0))^3 * (sqrt (u 2))^3 *
          (∏ i,twoBandDisplacementDensity (sqrt (M.κ*u i)) (lifts δ q i)) := by
  intro δ u τ
  rw [dirWeight,return_weight_lifts M.hk δ M.m (left q) (depths_pos q h 0),
    return_weight_lifts M.hk δ M.m (right q) (depths_pos q h 2),
    Fin.prod_univ_four,mul_add (2*M.m),neg_add,Real.exp_add]
  rw [show τ 0=(left q).1.1.1 from rfl, show τ 1=(left q).1.1.2 from rfl,
    show τ 2=(right q).1.1.1 from rfl, show τ 3=(right q).1.1.2 from rfl,
    show u 0=firstR (left q) from rfl, show u 1=lastR (left q) from rfl,
    show u 2=firstR (right q) from rfl, show u 3=lastR (right q) from rfl,
    show lifts δ q 0=firstLift (left q) from rfl,
    show lifts δ q 1=lastLift δ (left q) from rfl,
    show lifts δ q 2=firstLift (right q) from rfl,
    show lifts δ q 3=lastLift δ (right q) from rfl]
  ring

end UV.BandExchange
