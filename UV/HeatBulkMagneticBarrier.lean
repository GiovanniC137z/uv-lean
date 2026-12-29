import UV.HeatBulkMagneticLocalization

/-! Smooth even frequency windows detect a strict violation of a continuous upper bound away from zero. -/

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

variable {f b U:ℝ→ℝ}
theorem Matches.neg (m:Matches f b):Matches (fun q=>-f q) (fun x=>-b x):=by
  intro u a
  obtain ⟨i,j,h⟩:=m u a
  have t (F:ℝ→ℝ):traceAt u (fun q=>-F q)= -traceAt u F:=by ext q;simp [traceAt]
  rw [t f,t (fun q=>b (q^2))]
  simp only [Pi.neg_apply,integral_neg]
  exact ⟨i.neg,j.neg,congrArg Neg.neg h⟩

theorem Matches.barrier (m:Matches f b) {Q:ℝ→Prop} (hQ:∀ᵐ q:ℝ ∂volume,Q q)
    {x:ℝ} (p:0<x) (cb:ContinuousAt b x) (cU:ContinuousAt U x)
    (bounds:∀ᶠ y in 𝓝 x,∀ q:ℝ,q^2=y→Q q→f q≤U y):b x≤U x:=by
  by_contra! h
  let η:=(b x-U x)/2
  have t:0<η:=half_pos (sub_pos.mpr h)
  have r:∀ᶠ y in 𝓝 x,η<b y-U y:=(cb.sub cU).eventually (lt_mem_nhds
    (half_lt_self (sub_pos.mpr h)))
  obtain ⟨u,a,l,z⟩:=isolate p (bounds.and r)
  obtain ⟨i,j,d⟩:=m u a
  have w:=mul_pos time_pos t
  have e:0<∫ q,timeFactor*η*u.val q^2:=integral_pos_of_integrable_nonneg_nonzero
    (continuous_const.mul (u.smooth.continuous.pow 2))
    ((test_int u).const_mul _) (fun q=>mul_nonneg w.le (sq_nonneg _))
    (mul_pos w (pow_pos l 2)).ne'
  have g:(∫ q,timeFactor*η*u.val q^2)≤
      ∫ q,traceAt u (fun q=>b (q^2)) q-traceAt u f q:=by
    refine integral_mono_ae ((test_int u).const_mul _) (j.sub i) ?_
    filter_upwards [hQ] with q v
    by_cases empty:u.val q=0
    · simp [traceAt,empty]
    obtain ⟨l,s⟩:=z q empty
    have y:=l q rfl v
    have k:η≤b (q^2)-f q:=s.le.trans (sub_le_sub_left y _)
    simp only [traceAt]
    rw [←mul_sub,mul_right_comm timeFactor η]
    exact mul_le_mul_of_nonneg_left k (mul_nonneg time_pos.le (sq_nonneg _))
  rw [integral_sub j i,d,sub_self] at g
  exact e.not_ge g

end Magnetic
end Volume
end UV.HeatBulk
