import UV.WilsonChargeProbeAverage

/-! Averaging the independent boundary fluctuation commutes with inserting
a square-integrable boundary observable in the physical source. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
variable {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
  {μ : Measure Ω} {ν : Measure Υ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem marginal_mem_two {B : Ω × Υ→ℝ} (hb : MemLp B 2 (μ.prod ν)) :
    MemLp (fun y => ∫ z,B (y,z) ∂ν) 2 μ := by
  have bi := hb.integrable (by norm_num)
  have bs := hb.integrable_sq
  apply (memLp_two_iff_integrable_sq bi.integral_prod_left.aestronglyMeasurable).mpr
  apply bs.integral_prod_left.mono' ((continuous_id.pow 2).comp_aestronglyMeasurable bi.integral_prod_left.aestronglyMeasurable)
  filter_upwards [bi.prod_right_ae,bs.prod_right_ae] with y hy h2
  have jensen := (Even.convexOn_pow (𝕜:=ℝ) even_two).map_integral_le (continuous_id.pow 2).continuousOn
    isClosed_univ (.of_forall fun _ => trivial) hy h2
  simpa only [id_eq,Real.norm_eq_abs,abs_pow,sq_abs] using jensen

theorem joint_boundary_integral {B : Ω × Υ→ℝ} (hb : MemLp B 2 (μ.prod ν)) (N : Ω→ℂ)
    (tests : ∀ f : Ω→ℂ,MemLp f 2 μ → Integrable (fun y => f y*N y) μ) :
    Integrable (fun p : Ω × Υ => (B p:ℂ)*N p.1) (μ.prod ν) ∧
    (∫ p : Ω × Υ,(B p:ℂ)*N p.1 ∂μ.prod ν) = ∫ y,Complex.ofReal (∫ z,B (y,z) ∂ν)*N y ∂μ := by
  have mN : AEStronglyMeasurable N μ := by simpa using (tests _ (memLp_const (1:ℂ))).aestronglyMeasurable
  let C := fun y => ∫ z,‖B (y,z)‖ ∂ν
  have test := tests (fun y => (C y:ℂ)) (marginal_mem_two hb.norm).ofReal
  have nn (y) : 0≤C y := integral_nonneg fun _ => norm_nonneg _
  have absI : Integrable (fun y => C y*‖N y‖) μ := by
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn _)] using test.norm
  have meas : AEStronglyMeasurable (fun p : Ω × Υ => (B p:ℂ)*N p.1) (μ.prod ν) := (hb.ofReal (K:=ℂ)).1.mul (mN.comp_quasiMeasurePreserving (measurePreserving_fst (μ:=μ) (ν:=ν)).quasiMeasurePreserving)
  have joint := (integrable_prod_iff meas).mpr (show _ ∧ _ from ⟨?_,?_⟩)
  case refine_1 =>
    filter_upwards [(hb.integrable (by norm_num)).prod_right_ae] with y hy
    exact hy.ofReal.mul_const (N y)
  case refine_2 =>
    simpa only [norm_mul,Complex.norm_real,integral_mul_const] using absI
  refine ⟨joint,?_⟩
  rw [integral_prod _ joint]
  simp only [integral_mul_const,integral_complex_ofReal]

end UV.WilsonCharge
