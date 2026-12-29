import UV.HeatBulkScreen

/-! The centered log of the actual determinant is bounded in the sampled Maxwell metric. The constant is the one from the all-mass theorem. -/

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


variable {I:Type} [Fintype I] (k:I→MeanZeroMode)

theorem cost_nn (X:Slots I→ℝ):0≤metric (sampling a R k) X:=
  Finset.sum_nonneg fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem screened (X:Slots I→ℝ) (hk : Function.Injective k) :
    Controlled (finiteField hr a k X) (4*metric (sampling a R k) X) := by
  let Z := feeds hr a k X
  have h := screened_strength (a:=a) hr k X
  have hX : 0≤metric (sampling a R k) X := cost_nn k X
  refine ⟨by positivity,?_,?_⟩
  · change (∫ x,‖wave R k Z x‖^2 ∂cellVolume (frame hr)) ≤ _
    rw [(wave_integral hr k Z hk).2]
    apply (mul_le_mul_of_nonneg_left (power_le k Z) (vol_pos hr).le).trans
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  intro d
  apply (translation_price hr k Z hk d).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_left h
    (show 0≤4*(‖d‖/R)^2 by positivity)).trans_eq ?_)
  · unfold Z;exact le_of_eq (by ring)
  field_simp


def weak (a:ℝ) (hm:0<m) (e:ℝ):=coefficient a hm*e^2
theorem weak_nn:0≤weak a hm e:=mul_nonneg (coeff_pos hm).le (sq_nonneg _)
def penalty (a R:ℝ) (hm:0<m) (e:ℝ) (k:I→MeanZeroMode) (i:Slots I):=
  weak a hm e*sampling a R k i
theorem fee_size (X:Slots I→ℝ):
    metric (penalty a R hm e k) X=weak a hm e*metric (sampling a R k) X:=by
  simp only [metric,penalty,mul_assoc,Finset.mul_sum]

include hR in
theorem sampled_price (hk:Function.Injective k):
    Anisotropic (logProjected hr ha e m k) (penalty a R hm e k):=by
  intro x y
  rw [fee_size]
  have t:=exact_second_difference hR ha hm (finite_add hr a k x y) (finite_sub hr a k x y)
    (screened hr k y hk) e
  apply t.trans
  unfold weak coefficient
  linarith only [mul_nonneg (sq_nonneg e) (cost_nn (R:=R) (a:=a) k y)]

end Volume
end UV.HeatBulk
