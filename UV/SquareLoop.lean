import UV.SquareDisintegrate
import UV.SquareSpinConditional

/-! The spin trace and oriented area are evaluated on the closed four-hop fiber itself. The six-plane reduction and sign are independent of the scale. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



def T (z : Quad) := (trace z.1.1.1 z.1.1.2 z.1.2 z.2).re
def A12 (z : Quad) := area z.1.1.1 z.1.1.2 z.1.2 z.2
def closed (σ : ℝ) (z : (V × V) × V) := hops σ (z,0)
theorem closed_mp (σ : ℝ) : MeasurePreserving (closed σ) triple (bridge σ 0) :=
  ⟨((cont_hops σ).comp (continuous_id.prodMk continuous_const)).measurable,rfl⟩

theorem physical_T (σ : ℝ) (z : (V × V) × V) : T (closed σ z)=observed σ z := by
  simp [T,closed,hops,clifford,observed,spin]
theorem physical_stat (σ : ℝ) (z : (V × V) × V) :
    T (closed σ z) * A12 (closed σ z)^2=statistic σ z := by
  rw [physical_T]
  simp [A12,closed,hops,area_chart,observed,statistic]

theorem conditioned {σ : ℝ} (hσ : 0<σ) :
    ∀ᵐ z ∂triple, 4*triple[(T ∘ closed σ)|seen] z/σ^4=F (U z) (Vv z) := by
  have he : T ∘ closed σ = observed σ := funext (physical_T σ)
  rw [he]
  filter_upwards [conditional_spin σ] with z hz
  rw [←hz]
  change 4*(σ^4/4*F (U z) (Vv z))/σ^4=_
  field_simp

theorem square_moment {σ : ℝ} (hσ : 0<σ) :
    Integrable (fun z => T z * A12 z^2) (bridge σ 0) ∧
    (∫ z,T z * A12 z^2 ∂bridge σ 0)/σ^8 =
    (∫ z,F z.2 z.1 * gram z.2 z.1 ∂pairLaw)/96 ∧
    (∫ z,T z * A12 z^2 ∂bridge σ 0)/σ^8 = -3 := by
  have hm : Measurable (fun z => T z*A12 z^2) := by
    simp_rw [T,clifford,Complex.ofReal_re]
    apply Continuous.measurable
    unfold ordered dot A12 area edge
    fun_prop
  have hp := closed_mp σ
  constructor
  · apply (hp.integrable_comp hm.aestronglyMeasurable).mp
    simp_rw [Function.comp_def,physical_stat]
    exact statistic_int σ
  · rw [←hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
    simp_rw [physical_stat]
    exact plane_share hσ

end UV.ClosedSquare
