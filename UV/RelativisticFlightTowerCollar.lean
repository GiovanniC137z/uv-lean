import UV.RelativisticFlightTowerKernel
import UV.ContinueCollarDirichletSpectrum

/-! The ordered real radial eigenfunctions after multiplication by r², in every angular channel. The bound is deduced from their weak eigen-equations, without assuming a counting estimate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower

abbrev Level:=ℤ × ℕ
abbrev State:=Level × Fin 2

/-- Removing the constant angular floor only. Values at the single singular
endpoint do not affect the form. -/
def excess (j:ℤ) (r:ℝ):=if r=0 then 0 else potential j r-(j:ℝ)^2
theorem excess_nn (j:ℤ) (r:ℝ) (a:r∈Icc (0:ℝ) 1):0≤excess j r:=by
  rw [excess]
  split
  · exact le_rfl
  rename_i h
  have p:=a.1.lt_of_ne (Ne.symm h)
  apply sub_nonneg.mpr
  unfold potential
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact (le_div_iff₀ (pow_pos p 8)).mpr (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ a.1 a.2))

/-- Spectral coordinates of the quartic Friedrichs collar, with no radial or angular cutoff.
The weak equation is written after subtraction of the angular constant j². -/
structure Collar where
  ground:ℝ
  base:0≤ground
  level:Level→ℝ
  nn:∀ q,0≤level q
  lowest:level (0,0)=0
  ordered:∀ j,Monotone (fun n=>level (j,n))
  f:Level→ℝ→ℝ
  g:Level→ℝ→ℝ
  c:∀ q,ContinuousOn (f q) (Icc 0 1)
  deriv:∀ q r,r∈Ioo 0 1→HasDerivAt (f q) (g q r) r
  tip:∀ q,f q 0=0
  wall:∀ q,f q 1=0
  grad:∀ q,IntervalIntegrable (g q) volume 0 1
  kin:∀ j i n,IntervalIntegrable (fun r=>g (j,i) r*g (j,n) r) volume 0 1
  form:∀ j i n,IntervalIntegrable (fun r=>g (j,i) r*g (j,n) r+
    excess j r*(f (j,i) r*f (j,n) r)) volume 0 1
  orth:∀ j i n,(∫ r in (0:ℝ)..1,f (j,i) r*f (j,n) r)=if i=n then 1 else 0
  weak:∀ j i n,(∫ r in (0:ℝ)..1,g (j,i) r*g (j,n) r+
    excess j r*(f (j,i) r*f (j,n) r))=if i=n then level (j,i)+ground-(j:ℝ)^2 else 0

namespace Collar
variable (C:Collar)

theorem compare (j:ℤ) (n:ℕ):π^2*((n:ℝ)+1)^2+(j:ℝ)^2≤C.level (j,n)+C.ground:=by
  apply le_sub_iff_add_le.mp
  refine dirichlet_eigenfamily_energy_lower n (excess j)
    (fun i=>C.f (j,i.val)) (fun i=>C.g (j,i.val))
    (fun i=>C.level (j,i.val)+C.ground-(j:ℝ)^2)
    (excess_nn j) (fun i=>sub_le_sub (add_le_add (C.ordered j (show i.val≤n from Nat.le_of_lt_succ i.isLt)) le_rfl) le_rfl)
    (fun _=>C.c _) (fun _=>C.deriv _) (fun _=>C.tip _) (fun _=>C.wall _)
    (fun _=>C.grad _) (fun _ _=>C.kin ..) (fun _ _=>C.form ..) ?_ ?_
  · intro i l; simpa only [Fin.val_inj] using C.orth j i.val l.val
  intro i l;simpa only [Fin.val_inj] using C.weak j i.val l.val
end Collar

end Tower

end Model

end UV.OpticalMoment
