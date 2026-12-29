import UV.MagneticConversionClusterDraw

/-! Measurable Gaussian realization at variable centers and times, including rank changes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]


abbrev Family (ι:Type) [Fintype ι]:={A:ι→ι→ℝ // Corr (Matrix.of A)}

theorem continuous_sqrt_entry (i j:ι):
    Continuous (fun A:Family ι=>CFC.sqrt (Matrix.of A.val) i j):=by
  rw [continuous_iff_continuousAt]
  intro A
  rw [Metric.continuousAt_iff]
  intro ε p
  let u:=ε/2/(1+Fintype.card ι)
  have q:0<u:=by unfold u;positivity
  refine ⟨u^2,by positivity,fun B h=>?_⟩
  rw [Subtype.dist_eq,dist_pi_lt_iff (by positivity)] at h
  have e (k l:ι):|Matrix.of B.val k l-Matrix.of A.val k l|≤u^2:=by
    have v:=((dist_pi_lt_iff (by positivity)).mp (h k) l).le
    rw [Real.dist_eq] at v
    exact v
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (root_holder B.prop.pos A.prop.pos q.le e i j) ?_
  unfold u
  rw [mul_div_cancel₀ _ (by positivity)]
  linarith

theorem measurable_draw {α:Type} [MeasurableSpace α] {A:α→Cov ι}
    (a:∀ x,Corr (A x)) (h:∀ i j,Measurable (fun x=>A x i j))
    {z:α→Sample ι} (m:Measurable z):
    Measurable (fun x=>draw (A x) (z x)):=by
  let g:α→Family ι:=fun x=>⟨fun i j=>A x i j,a x⟩
  have t:Measurable g:=by
    apply Measurable.subtype_mk
    exact measurable_pi_iff.mpr fun i=>measurable_pi_iff.mpr fun j=>h i j
  have w (i j:ι):Measurable (fun x=>CFC.sqrt (A x) i j):=
    (continuous_sqrt_entry i j).measurable.comp t
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x=>∑ j,CFC.sqrt (A x) i j*z x j)
  fun_prop


end Cluster
end UV.Conversion
