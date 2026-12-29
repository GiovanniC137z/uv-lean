import UV.RelativisticFlightFinish
import UV.OpticalEndpointBundleStrict

/-! One spatial mode of the diagonal reference. The same pair matrix is used on every time restriction. Its spatial adjoint is the opposite corner. The charged rate changes with the momentum while the path and the heat width stay fixed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}

structure PairSpecies (d:ℕ) where
  shift:Fin d→Fin d→ℤ
  value:ℝ→S→Fin d→Fin d→ℂ
  m:Measurable (fun z:ℝ × S × Fin d × Fin d=>value z.1 z.2.1 z.2.2.1 z.2.2.2)
  C:ℝ
  nn:0≤C

variable (D:PairSpecies d)
def admitsPair:=∀ r∈Ioc (0:ℝ) 1,∀ x:S,∀ i j,‖D.value r x i j‖≤D.C*M.envelope r x

def particle (k:Site):Model:={M with m:=Flight.energy M.m ‖M.charged k‖,hm:=energy_pos M.hm _}

theorem particle_ge (k:Site):M.m≤(M.particle k).m:=energy_ge ..

abbrev spinCount (d:ℕ):Measure (Fin d):=Measure.count
abbrev film (d:ℕ):=Lp ℂ 2 (M.spaceTime (spinCount d))
abbrev filmIndex (d:ℕ):=(has_complex_basis (M.spaceTime (spinCount d))).choose
instance film_count (d:ℕ):Countable (M.filmIndex d):=
  (has_complex_basis (M.spaceTime (spinCount d))).choose_spec.1
def filmBasis (d:ℕ):HilbertBasis (M.filmIndex d) ℂ (M.film d):=
  Classical.choice (has_complex_basis (M.spaceTime (spinCount d))).choose_spec.2

def spinAmplitude (q:M.History) (k:Site) (t:ℝ) (i j:Fin d):ℂ:=
  if M.admitsPair D ∧ M.inside q.1 then
    M.shift (D.shift i j) q t*D.value (q.1.val (M.clip t)) (M.charged k) i j else 0

theorem spin_read (h:M.admitsPair D) (q:M.History) (h₁:M.inside q.1)
    (k:Site) {t:ℝ} (a:t∈Icc 0 M.T) (i j:Fin d):
    M.spinAmplitude D q k t i j=M.shift (D.shift i j) q t*D.value (q.1.val t) (M.charged k) i j:=by
  rw [spinAmplitude,if_pos ⟨h,h₁⟩,M.clip_self a]

theorem spin_cap (q:M.History) (k:Site) (t:ℝ) (i j:Fin d):
    ‖M.spinAmplitude D q k t i j‖≤D.C*M.envelope (q.1.val (M.clip t)) (M.charged k):=by
  rw [spinAmplitude]
  split
  · rename_i h
    rw [norm_mul,M.shift_unit,one_mul]
    exact h.1 _ ⟨q.1.property _ (M.clip_in t),h.2 _ (M.clip_in t)⟩ _ i j
  rw [norm_zero]
  exact mul_nonneg D.nn (M.envelope_nn ..)

end Model

end UV.OpticalMoment
