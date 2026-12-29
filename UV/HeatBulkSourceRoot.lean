import UV.HeatBulkBulkTail
import UV.PhotonLimitExponential

/-! Evenness of the true projected determinant takes the square root of the two-source bound, with no factor of two lost in the variance proxy. -/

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
variable (u:Input)

theorem finite_exp {I:Type} [Fintype I] {f:(I→ℝ)→ℝ} (c:Continuous f)
    (b:∃ C:ℝ,∀ x,f x≤C) (e:∀ x,f (-x)=f x) {δ:ℝ} (p:δ<1)
    (l:∀ x h,|f (x+h)+f (x-h)-2*f x|≤δ*power h) (v:I→ℝ) (t:ℝ) (j:ℕ):
    (∫ x,capped t j (pairing v x)*exp (f x) ∂iid I)≤
      priceTilt t δ (power v)*(∫ x,exp (f x) ∂iid I):=by
  let W:=fun x=>exp (f x)
  have h:TwoSources (iid I) W (pairing v) δ (power v):=
    finite_sources (MeasurePreserving.id (iid I)) c b p l v
  obtain ⟨a,d⟩:=h t
  have r (x:I→ℝ):turnOn W (pairing v) t (-x)=turnOn W (pairing v) (-t) x:=by
    simp only [turnOn,W,pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,e,neg_mul]
  have y: (∫ x,turnOn W (pairing v) t x ∂iid I)=(∫ x,turnOn W (pairing v) (-t) x ∂iid I):=by
    have z:=integral_map (μ:=iid I) reverse_iid.measurable.aemeasurable
      (show AEStronglyMeasurable (turnOn W (pairing v) t) ((iid I).map (fun x=>-x)) by
        rw [reverse_iid.map_eq];exact a.1)
    rw [reverse_iid.map_eq] at z
    simp_rw [r] at z
    exact z
  rw [←y,←sq] at d
  have q:∀ x,0≤W x:=fun _=>(exp_pos _).le
  refine le_trans ?_ (le_of_sq_le_sq d (mul_nonneg (exp_pos _).le (integral_nonneg q)))
  exact integral_mono_of_nonneg (ae_of_all _ fun x=>mul_nonneg (capped_nn ..) (q x)) a
    (ae_of_all _ fun x=>mul_le_mul_of_nonneg_right (min_le_right ..) (q x))

end Volume
end UV.HeatBulk
