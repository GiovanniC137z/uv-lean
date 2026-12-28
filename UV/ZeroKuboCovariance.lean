import UV.ZeroKuboNormal

/-! Connected moments of the tilted probability. Under pullback only the finite Gaussian marginal is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def testMoment (W Y : Ω → ℝ) (j : ℕ) := ∫ x, Y x^j*W x ∂μ

def variance (W Y : Ω → ℝ) :=
  testMoment μ W Y 2/testMoment μ W Y 0 - (testMoment μ W Y 1/testMoment μ W Y 0)^2

theorem test_at_zero (W Y : Ω → ℝ) : testMoment μ W Y 0=∫ x,W x ∂μ := by simp [testMoment]

variable {μ} {V : Cube n → ℝ} {X : Ω → Cube n} (h : MeasurePreserving X μ (normal n))
    (hv : BoundedLog V) (u : Cube n)

include h hv
theorem projected_moment (j : ℕ) :
    testMoment μ (fun z => Real.exp (V (X z))) (fun z => probe u (X z)) j =
      amplitude n * moment V u j 0 := by
  let f := fun x => (probe u x)^j*Real.exp (V x)
  have hf : Continuous f := ((probe_cont u).pow _).mul hv.cont.rexp
  change (∫ z,f (X z) ∂μ)=_
  rw [←integral_map h.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ:=μ.map X)),h.map_eq,normal_integral]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [f,moment,inserted,tilt,exponent,zero_mul,add_zero,mul_assoc,← Real.exp_add,
    sub_eq_add_neg,neg_div]

theorem projected_variance :
    variance μ (fun z => Real.exp (V (X z))) (fun z => probe u (X z)) = connected V u := by
  have he : moment V u 0 0 = Z V u 0 := by simp [moment,inserted,Z]
  simp only [variance,projected_moment h hv,he,connected,
    mul_div_mul_left _ _ (amplitude_pos n).ne']

theorem projected_comparison {δ : ℝ} (hc : Curvature V δ) (hδ : 0≤δ) :
    let z := variance μ (fun z => Real.exp (V (X z))) (fun z => probe u (X z))
    quad u/(1+δ)≤z ∧ (δ<1 → z≤quad u/(1-δ)) := by
  rw [projected_variance h hv]
  exact ⟨comparison_lower hv u hc hδ,comparison_upper hv u hc⟩

end UV.SlabPhoton
