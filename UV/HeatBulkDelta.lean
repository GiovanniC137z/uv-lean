import UV.HeatBulkExtract

/-! From the exact determinant comparison to a uniform bound on the tilted mean difference, for arbitrary finite projections and any test displacement. -/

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
variable {I:Type} [Fintype I] (k:I→MeanZeroMode)
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (X:Ω→Slots I→ℝ)
   (u:Slots I→ℝ)

include hR hm in
theorem delta_int [IsFiniteMeasure μ] (j:Measurable X) (hk:Function.Injective k) (t:ℝ):
    Integrable (fun x=>delta (logProjected hr ha e m k) (X x) u t) μ:=by
  have d:Continuous (fun y=>delta (logProjected hr ha e m k) y u t):=by
    unfold delta
    have:=projected_cont hr hR ha e k m
    fun_prop
  refine (integrable_const (coefficient a hm*e^2*power (t • u))).mono'
    (d.measurable.comp j).aestronglyMeasurable ?_
  exact ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact projected_second hr hR ha hm e k hk _ _

def massRate (a M:ℝ) (_hm:0<m):=m/cushion a M
theorem massRate_pos {M:ℝ} (w:0≤M):0<massRate a M hm:=div_pos hm (cushion_pos a w)
def error (a:ℝ) (hm:0<m) {M:ℝ} (w:0≤M):=2*Fluctuation.cost a (massRate_pos (a:=a) hm w)
theorem error_nn {M:ℝ} (w:0≤M):0≤error a hm w:=mul_nonneg (by norm_num) (Fluctuation.cost_nn ..)

include hR in
theorem mark [IsProbabilityMeasure μ] (j:Measurable X) (hk:Function.Injective k)
    {M:ℝ} (h:Clocks μ M (base (a:=a) hr k X)) (t:ℝ):
    |(∫ x,delta (logProjected hr ha e m k) (X x) u t ∂μ)-delta (logProjected hr ha e m k) 0 u t|≤
      (error a hm h.nn*e^4*power u)*t^2:=by
  let f:=fun y=>delta (logProjected hr ha e m k) y u t
  have i:Integrable (fun x=>f (X x)) μ:=delta_int hr hR ha hm e k X u j hk t
  have r:Integrable (J hr k X u ha e m t) μ:=by
    simp only [show J hr k X u ha e m t=(fun x=>2*(f (X x)-f 0)) from
      funext (J_eq hr hR ha e k X u m t)]
    exact (i.sub (integrable_const _)).const_mul _
  have v:=mixed_exact ha (period_gap hr hR) h e
    (G:=directions (a:=a) hr k X (t • u)) (H:=directions (a:=a) hr k X (-(t • u)))
    (fun x s=>finite_add hr a k (signed (X x) s) (t • u))
    (fun x s=>shifted hr k (signed (X x) s) (t • u))
    hm (massRate_pos (a:=a) hm h.nn) rfl (controlled hr ha k (t • u) hk) r
  have l:= (abs_integral_le_integral_abs (f:=J hr k X u ha e m t) (μ:=μ)).trans v
  simp_rw [J_eq hr hR ha e k X u m t] at l
  rw [integral_const_mul,integral_sub i (integrable_const _),integral_const,show μ.real univ=1 by simp,
    one_smul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),power_smul] at l
  unfold error
  unfold f at l
  linarith only [l]

end Volume
end UV.HeatBulk
