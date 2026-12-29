import UV.HeatBulkMagneticRegular

/-! An elementary reciprocal estimate converts the two Maxwell multipliers to a relative error. It remains valid when the spatial weight vanishes. -/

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
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)

theorem reciprocal {d w z:ℝ} (p:0≤d) (h:d≤1/2) (c:0≤w)
    (l:w/(1+d)≤z) (u:z≤w/(1-d)):
    0≤z ∧ |z-w|≤2*d*w:=by
  refine ⟨(div_nonneg c (by positivity)).trans l,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · rw [sub_le_iff_le_add]
    refine u.trans ((div_le_iff₀ (by linarith:0<1-d)).mpr ?_)
    have t:=mul_nonneg (mul_nonneg p (by linarith:0≤1-2*d)) c
    linarith only [t]
  rw [sub_le_comm]
  refine le_trans ((le_div_iff₀ (by positivity:0<1+d)).mpr ?_) l
  linarith only [mul_nonneg (add_nonneg p (mul_nonneg (by norm_num:0≤(2:ℝ)) (sq_nonneg d))) c]

def baseline (g:Window S) (q:ℝ) (k:S):=g.weight k/(q^2+‖k‖^2)

theorem kernel_bounds (b:M.Bounds (join q k) (K (join q k))):
    0≤kernel K g q k ∧
    |kernel K g q k-baseline g q k|≤2*M.modulation (join q k)*baseline g q k:=by
  have p:=M.modulation_range (join q k)
  have t:M.δ≤1/8:=M.reg.weak_charge
  refine reciprocal p.1 (by linarith [p.2])
    (div_nonneg (g.w_nn k) (by positivity)) ?_ ?_
  · have l:=mul_le_mul_of_nonneg_left (b.bracket (g.vector k)).1 spatial_pos.le
    rw [Model.low,plane_fix (g.orth q k),length] at l
    exact le_trans (le_of_eq (by unfold baseline Window.weight;ring)) l
  have u:=mul_le_mul_of_nonneg_left (b.bracket (g.vector k)).2 spatial_pos.le
  rw [Model.high,plane_fix (g.orth q k),length] at u
  exact u.trans_eq (by unfold baseline Window.weight;ring)

end Magnetic
end Volume
end UV.HeatBulk
