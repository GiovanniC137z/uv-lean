import UV.ZeroKuboStepDet

/-! Uniform kernel error on a fixed torus controls the entire infinite Hilbert matrix. No uniformity of this continuity estimate in the period is needed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


open UV.WilsonCharge
variable {X J : Type} [MeasurableSpace X] [Countable J]
    (μ : Measure X) [IsFiniteMeasure μ] (m : ℝ) (d : HilbertBasis J ℂ (Lp ℂ 2 μ))

theorem operator_table_close (K L : SlabKernel.Bounded X)
    {c : ℝ} (hc : 0≤c) (h : ∀ x y,‖K.val x y-L.val x y‖≤c) :
    dist (table μ d K) (table μ d L) ≤ c * μ.real univ := by
  let E : SlabKernel.Bounded X := {
    val := fun x y => K.val x y-L.val x y
    measurable := K.measurable.sub L.measurable
    bound := c
    nonneg := hc
    bounded := h }
  have he := table_difference μ d E K L L 0 (fun x y => by
    simp only [E,zero_smul,sub_zero])
  rw [zero_smul,sub_zero] at he
  rw [dist_eq_norm,← he]
  exact table_bound μ d E

theorem table_limit {α : Type} {l : Filter α}
    (K : α → SlabKernel.Bounded X) (L : SlabKernel.Bounded X)
    (h : ∀ c : ℝ, 0<c → ∀ᶠ t in l,∀ x y,‖(K t).val x y-L.val x y‖≤c) :
    Tendsto (fun t => table μ d (K t)) l (𝓝 (table μ d L)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let c := ε/(1+μ.real univ)
  have hp : 0 < c := by unfold c;positivity
  filter_upwards [h c hp] with t ht
  apply (operator_table_close μ d (K t) L hp.le ht).trans_lt
  have hh : c*(1+μ.real univ)=ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem restored_limit [DecidableEq J] {α : Type} {l : Filter α}
    (K : α → SlabKernel.Bounded X) (L : SlabKernel.Bounded X)
    (h : ∀ c : ℝ, 0<c → ∀ᶠ t in l,∀ x y,‖(K t).val x y-L.val x y‖≤c) :
    Tendsto (fun t => restoredHS (traceData μ m d (K t))) l (𝓝 (restoredHS (traceData μ m d L))) := by
  simp only [restoredHS,traceData,Complex.exp_zero,one_mul]
  exact (hs_det_continuous.tendsto _).comp ((table_limit μ d K L h).const_smul _)

end UV.SlabPhoton.Cells
