import UV.HeatBulkUniform
import UV.PhotonLimitSlots
import UV.PhotonLimitControl

/-! A bounded measurable representative of the exact untruncated normalized photon density. Only a Gaussian null set can differ from the original field formula. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

open PhotonLimit
open scoped Classical
abbrev Key:=ModeSlot 4
abbrev Input:=PhotonLimit.Slots Key


def rep (hr:0<R) (hR:1≤R) (ha:0<a) (m e:ℝ) (x:Sample):=
  min (maxWeight ha m (frame hr))
    (max 1 ((actual_meas hr hR ha e m).mk (exactWeight hr ha e m) x))

theorem rep_eq:exactWeight hr ha e m=ᵐ[commonGaussian 4] rep hr hR ha m e:=by
  filter_upwards [(actual_meas hr hR ha e m).ae_eq_mk] with x hx
  have t:1≤exactWeight hr ha e m x ∧ exactWeight hr ha e m x≤maxWeight ha m (frame hr):=
    weight_interval ha e m (realField hr ha x)
  rw [rep,←hx,max_eq_right t.1,min_eq_right t.2]

def density (hr:0<R) (hR:1≤R) (ha:0<a) (m e:ℝ):Weight (commonGaussian 4) where
  f:=rep hr hR ha m e
  meas:=measurable_const.min (measurable_const.max (actual_meas hr hR ha e m).measurable_mk)
  pos x:=le_min (Real.exp_pos _).le (zero_le_one.trans (le_max_left ..))
  bounded:=by
    refine ⟨maxWeight ha m (frame hr),fun x=>?_⟩
    rw [Real.norm_of_nonneg (show 0≤rep hr hR ha m e x from
      le_min (Real.exp_pos _).le (zero_le_one.trans (le_max_left ..)))]
    exact min_le_left ..
  int:=((integrable_const _).mono' (actual_meas hr hR ha e m)
    (exact_dom hr ha e m)).congr (rep_eq hr hR ha e)
  nonzero:=(zero_lt_one.trans_le (normalization hr hR ha e m)).trans_eq
    (integral_congr_ae (rep_eq hr hR ha e))

theorem density_eq:exactWeight hr ha e m=ᵐ[commonGaussian 4] (density hr hR ha m e).f:=
  rep_eq hr hR ha e

theorem moment_eq (u:Sample→ℝ) (j:ℕ):
    testMoment (commonGaussian 4) (density hr hR ha m e).f u j=
      testMoment (commonGaussian 4) (exactWeight hr ha e m) u j:=
  integral_congr_ae ((density_eq (m:=m) hr hR ha e).symm.mono fun _ h=>congrArg (_*·) h)

def photon (hr:0<R) (hR:1≤R) (ha:0<a) (m e:ℝ):
    Input→ₗ[ℝ] (density hr hR ha m e).law.H:=
  (density hr hR ha m e).test.comp (whiteMap normalized_law).toLinearMap

end Volume
end UV.HeatBulk
