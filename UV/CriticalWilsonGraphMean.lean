import UV.CriticalWilsonMeasurableBox

/-! Domination uniform in both box sizes. Remove the transverse and charged boxes while retaining the same, possibly correlated, L² Maxwell insertion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (t:DepthPoint)

variable {J:Sample→ℂ} (h:Insert J) (n:ℕ)

def boxMean (J:Sample→ℂ) (n:ℕ) (q:Finset WholeIndex) (r:Sample→Sample):=
  ∫ X,response (B.boxSource v w t q (r X)) n * J X ∂μ

include h

theorem mean_limit {I:Type} {L:Filter I} [L.IsCountablyGenerated]
    {q:I→Finset WholeIndex} {r:I→Sample→Sample} (hr:∀ i,Measurable (r i))
    (hw:∀ i X,(B.held t (r i X)).M≤(B.held t X).M)
    {u:Sample→ℂ} (p:∀ X,Tendsto
      (fun i=>response (B.boxSource v w t (q i) (r i X)) n) L (𝓝 (u X))):
    Tendsto (fun i=>B.boxMean v w t J n (q i) (r i)) L (𝓝 (∫ X,u X * J X ∂μ)):=by
  obtain ⟨C,c,b⟩:=joint_rate B.D (B.pos t) (B.held t) v w B.m (B.held_one t) n
  let d:ℂ:=n.factorial
  unfold boxMean
  apply tendsto_integral_filter_of_dominated_convergence
    (fun X=>(C*((B.held t X).M^(n*n)*‖J X‖))/‖d‖)
    (.of_forall (fun i=>?_)) _ (((B.held_moments t h (n*n)).const_mul C).div_const _)
  · exact ae_of_all _ fun X=>(p X).mul_const _
  · refine .of_forall fun i=>ae_of_all _ fun X=>?_
    dsimp only
    rw [response,div_mul_eq_mul_div,norm_div,norm_mul,←mul_assoc]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right ((b (q i) (r i X) 0).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (B.held t (r i X)).hm (hw i X) _) c)) (norm_nonneg _)
  exact (((measurable_jet (B.box_smooth v w t (q i)) (B.box_meas v w t (q i)) n 0).comp
    (hr i)).div_const d |>.mul h.meas).aestronglyMeasurable

theorem transverse (q:Finset WholeIndex):
    Tendsto (fun S=>B.boxMean v w t J n q (truncate S)) atTop (𝓝 (B.boxMean v w t J n q id)):=
  B.mean_limit v w t h n (q:=fun _=>q) (r:=truncate) truncate_meas (B.held_shrink t)
    (u:=fun X=>response (B.boxSource v w t q X) n) (B.box_truncate v w t q n)

theorem charged:
    Tendsto (fun q=>B.boxMean v w t J n q id) atTop (𝓝 (response (B.avg v w J t) n)):=by
  have g:=B.mean_limit v w t h n (q:=id) (r:=fun _=>id)
    (fun _=>measurable_id) (fun _ _=>le_rfl) (u:=fun X=>response (B.rawSource v w t X) n)
    (B.box_charged v w t n)
  simp only [response,div_mul_eq_mul_div,integral_div] at g
  rw [response,(B.avg_orders v w h t).2]
  exact g

end Chords
end UV.CriticalWilson
