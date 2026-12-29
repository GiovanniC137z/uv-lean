import UV.HeatBulkMagneticTheorem

/-! Ordinary rational majorant and strictly positive lower bound before taking the one-dimensional inverse transform. -/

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
namespace Annulus
variable (A:Annulus M)

theorem rational {q:ℝ} {k:S} (v:M.Bounds (join q k) (K (join q k))):
    (1/2)/(q^2+(A.b+A.ε))*A.g.weight k ≤ kernel K A.g q k ∧
    kernel K A.g q k ≤ 2/(q^2+A.b)*A.g.weight k:=by
  have d:=kernel_bounds q k A.g v
  have c:2*M.modulation (join q k)≤1/2:=by
    have y:=M.modulation_range (join q k)
    have e:M.δ≤1/8:=M.reg.weak_charge
    linarith only [e,y.2]
  have w:=A.g.w_nn k
  have h:0≤baseline A.g q k:=div_nonneg w (by positivity)
  obtain ⟨a,b⟩:=abs_le.mp (d.2.trans (mul_le_mul_of_nonneg_right c h))
  by_cases e:A.g.val k=0
  · simp only [baseline,A.empty k e,zero_div] at a b
    rw [A.empty k e,mul_zero,mul_zero]
    constructor <;> linarith only [a,b]
  obtain ⟨t,r⟩:=A.localize k e
  have l:=A.pos
  constructor
  · have f:=div_le_div_of_nonneg_left w
      (add_pos_of_nonneg_of_pos (sq_nonneg q) (l.trans t)) (add_le_add le_rfl r.le)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    unfold baseline at a
    linarith only [f,a]
  have f:=div_le_div_of_nonneg_left w (add_pos_of_nonneg_of_pos (sq_nonneg q) l)
    (add_le_add le_rfl t.le)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  unfold baseline at b h
  linarith only [b,h,f]

include H in
theorem rational_signal (r:Regular M K q) (v:0<q^2):
    (1/2)/(q^2+(A.b+A.ε))≤signal K A.g q ∧
    signal K A.g q≤2/(q^2+A.b):=by
  have i:=A.slice_int H v r
  have a:=integral_mono_ae (A.g.w_int.const_mul _) i (r.mono fun _ b=>(A.rational b).1)
  have b:=integral_mono_ae i (A.g.w_int.const_mul _) (r.mono fun _ b=>(A.rational b).2)
  rw [integral_const_mul,A.normalized,mul_one] at a b
  exact ⟨a,b⟩
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
