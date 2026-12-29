import UV.HeatBulkCompare
import UV.HeatBulkSymmetry
import UV.PhotonLimitEven

/-! The actual finite-projection density and its centered photon readings. Reversing the independent real Gaussian coordinates preserves the product law. -/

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

theorem exponential (m:ℝ) (x:Sample):
    projectedWeight hr ha e m s x=exp (logProjected hr ha e m (fun i:s=>i.val) (cut s x)):=by
  simp only [logProjected,logAt,Real.exp_log (weight_pos ..),projectedWeight,truncated]

def tilt (hr:0<R) (hR:1≤R) (ha:0<a) (e m:ℝ) (s:Finset MeanZeroMode):Weight (commonGaussian 4):=by
  have t:Measurable (projectedWeight hr ha e m s):=by
    rw [funext (exponential hr ha e s m)]
    exact ((projected_cont hr hR ha e (fun i:s=>i.val) m).rexp.measurable.comp (cut_law s).measurable)
  have p (x:Sample):1≤projectedWeight hr ha e m s x:=(weight_interval ha e m (truncated hr a s x)).1
  have i:Integrable (projectedWeight hr ha e m s) (commonGaussian 4):=
    (integrable_const _).mono' t.aestronglyMeasurable (projected_dom hr ha e m s)
  exact ⟨_,t,fun x=>zero_le_one.trans (p x),⟨maxWeight ha m (frame hr),fun x=>
    (Real.norm_of_nonneg (zero_le_one.trans (p x))).le.trans
      (weight_interval ha e m (truncated hr a s x)).2⟩,
    i,(show 0<(∫ _x:Sample,(1:ℝ) ∂commonGaussian 4) by simp).trans_le
      (integral_mono (integrable_const _) i p)⟩

theorem reverse_iid {L:Type} [Fintype L]:
    MeasurePreserving (fun x:L→ℝ=>-x) (iid L) (iid L):=by
  have r:=coordinates (id:L→L) Function.injective_id
  have t:MeasurePreserving (id:(L→ℝ)→(L→ℝ)) (white L) (iid L):=r
  have e:white L=iid L:=by simpa using t.map_eq
  rw [←e]
  exact reverse_white L

include hR in
theorem centered (m:ℝ) (u:Slots s→ℝ):
    testMoment (commonGaussian 4) (projectedWeight hr ha e m s)
      (fun x=>pairing u (cut s x)) 1=0:=by
  let f:=fun x=>pairing u x*Real.exp (logProjected hr ha e m (fun i:s=>i.val) x)
  have c:Continuous f:=by
    have:=projected_cont hr hR ha e (fun i:s=>i.val) m
    unfold f pairing
    fun_prop
  have t (x:Slots s→ℝ):f (-x)= -f x:=by
    simp only [f,even hr hR ha e, pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_mul]
  have h:=integral_map (μ:=iid (Slots s)) reverse_iid.measurable.aemeasurable
    (c.aestronglyMeasurable (μ:=_))
  rw [reverse_iid.map_eq] at h
  simp_rw [t,integral_neg] at h
  simp only [testMoment,pow_one,exponential]
  change (∫ x,f (cut s x) ∂commonGaussian 4)=_
  rw [←integral_map (cut_law s).measurable.aemeasurable c.aestronglyMeasurable,(cut_law s).map_eq]
  exact eq_zero_of_neg_eq h.symm

end Volume
end UV.HeatBulk
