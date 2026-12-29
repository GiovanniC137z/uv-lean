import UV.HeatBulkTilt
import UV.HeatBulkMass
import UV.HeatBulkDelta

/-! The tilted measure has the required line moments by charge symmetry and the earlier all-mass comparison, with no independence hypothesis on the tilted law. -/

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

open PhotonLimit UV.RelativeSoft.Chord Fluctuation
variable (s:Finset MeanZeroMode)

theorem pair_mem (u:Slots s→ℝ):
    MemLp (fun x=>pairing u (cut s x)) 2 (commonGaussian 4):=
  memLp_finset_sum _ fun i _=>(slot_lp normalized_law (embed s i)).const_mul _

theorem pair_square (W:Weight (commonGaussian 4)) (u:Slots s→ℝ):
    Integrable (fun x=>pairing u (cut s x)^2) W.lawMeasure:=by
  have h:=pair_mem s u
  have r:MemLp (fun x=>pairing u (cut s x)) 2 W.lawMeasure:=
    (memLp_congr_ae (W.ac.ae_le h.coeFn_toLp)).mp (W.lp (h.toLp _))
  exact (memLp_two_iff_integrable_sq r.1).mp r

theorem square_eq (u:Slots s→ℝ):
    (∫ x,pairing u (cut s x)^2 ∂(tilt hr hR ha e m s).lawMeasure)=
      variance (commonGaussian 4) (projectedWeight hr ha e m s) (fun x=>pairing u (cut s x)):=by
  rw [Weight.integral,variance,centered hr hR ha e,zero_div,zero_pow (by norm_num:2≠0),
    sub_zero,test_at_zero]
  rfl

include hR in
theorem pair_cost (w:weak a hm e≤1/8) (u:Slots s→ℝ):
    (∫ x,pairing u (cut s x)^2 ∂(tilt hr hR ha e m s).lawMeasure)≤2*power u:=by
  rw [square_eq]
  have v:0≤power u:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have e₀:coefficient a hm*e^2<1:=lt_of_le_of_lt w (by norm_num)
  apply ((cutoff_susceptibility hr hR ha hm e s u).2 e₀).trans
  rw [div_le_iff₀ (sub_pos.mpr e₀)]
  unfold weak at w
  nlinarith

def budget (a:ℝ):=4*Lattice.uniform a
theorem budget_nn:0≤budget a:=mul_nonneg (by norm_num) Lattice.uniform_nn

theorem clocks (w:weak a hm e≤1/8):
    Clocks (tilt hr hR ha e m s).lawMeasure (budget a)
      (base (a:=a) hr (fun i:s=>i.val) (cut s)):=by
  let k:=fun i:s=>i.val
  refine ⟨budget_nn,fun x z p v=>line_coords hr k (cut s x) p v z,?_,?_,?_⟩
  · intro p v
    simp only [base,signed,readout]
    exact (Finset.measurable_sum _ fun i _=>measurable_const.mul
      ((measurable_pi_apply i).comp (cut_law s).measurable))
  · intro p v
    simp only [base,signed,readout]
    exact pair_square s _ _
  · intro p v
    simp only [base,signed,readout]
    refine (pair_cost hr hR ha hm e s w _).trans ?_
    have t:=(strength (a:=a) hr k p v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Lattice.mass hr hR ha s) (by norm_num:(0:ℝ)≤2)) (sq_nonneg _))
    unfold budget
    linarith only [t]

end Volume
end UV.HeatBulk
