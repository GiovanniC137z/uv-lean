import UV.PhotonLimitMovingTest
import UV.ZeroKuboVacSusceptibility

/-! Reversal of all quadratures preserves free white noise. Every projected directed cycle of the neutral model has an even real logarithm. Thus its projected linear fields have zero mean. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open scoped Classical
variable {R a m σ g C:ℝ} (hr:0<R) (ha:0<a) (hs:0<σ) (hg:2*|g|<m)
  (hR:1≤R) (L q:ℝ)


theorem reverse_white (I:Type):MeasurePreserving (fun x:I→ℝ=>-x) (white I) (white I):=by
  refine ⟨measurable_pi_lambda _ (fun i=>(measurable_pi_apply i).neg),?_⟩
  let f:=fun _i:I=>Neg.neg (α:=ℝ)
  have p:=Measure.infinitePi_map_pi (fun _i:I=>gaussianReal 0 1) (f:=f)
    (fun _=>measurable_neg)
  have e:(fun i:I=>(gaussianReal 0 1).map (f i))=(fun _:I=>gaussianReal 0 1):=by
    funext i
    simp [f,gaussianReal_map_neg]
  refine p.trans ?_
  congr 1

theorem reverse_weight (a:ℝ) (n:ℕ) (x:Sample):weightProj hr m σ g a L q n (-x)=
    weightProj hr m σ g a L q n x:=by
  simp only [weightProj,←restore hr L q m σ g a,view,logAt,contribution,Vacuum.realPart,
    atSample,limited,truncated,SlabPhoton.cylinder,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,cos_neg]

include hs hg hR in
theorem projected_center (a:ℝ) (n:ℕ) (s:Finset Key) (u:Sample):
    testMoment (white Key) (weightProj hr m σ g a L q n) (SlabPhoton.cylinder s u) 1=0:=by
  let v:=weightProj hr m σ g a L q n
  let f:=fun x=>SlabPhoton.cylinder s u x*v x
  have mf:Measurable f:=(Finset.measurable_sum s (f:=fun i (x:Sample)=>u i*x i) fun i _=>measurable_const.mul
    (measurable_pi_apply i)).mul (projected_meas hr hs hg hR L q a n)
  have e (x:Sample):f (-x)= -f x:=by
    simp only [f,v,SlabPhoton.cylinder,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,
      reverse_weight hr L q,neg_mul]
  have h:=integral_map (μ:=white Key) (reverse_white Key).measurable.aemeasurable
    mf.aestronglyMeasurable
  rw [(reverse_white Key).map_eq] at h
  simp_rw [e,integral_neg] at h
  simp only [testMoment,pow_one]
  exact eq_zero_of_neg_eq h.symm


end UV.PhotonLimit
