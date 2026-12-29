import UV.RelativisticFlightConfig

/-! The Poisson product functional, including absolute integrability for every integrable mark. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {A:Type} [MeasurableSpace A] [Zero A] (μ:Measure A) [IsFiniteMeasure μ]

variable {𝕂:Type} [RCLike 𝕂] {g:A→𝕂}

omit [Zero A] in
theorem block_prod (f:A→𝕂) (n:ℕ):
    (∫ x,∏ i,f (x i) ∂block μ n)=(∫ x,f x ∂μ)^n:=by
  rw [block,integral_fintype_prod_eq_prod (E:=fun _:Fin n=>A) (fun _=>f)]
  simp

omit [Zero A] in
theorem block_norm (hg:Integrable g μ) (n:ℕ):
    (∫⁻ x,‖∏ i,g (x i)‖ₑ ∂block μ n)=ENNReal.ofReal ((∫ x,‖g x‖ ∂μ)^n):=by
  have h:Integrable (fun x=>∏ i,g (x i)) (block μ n):=
    Integrable.fintype_prod (f:=fun _:Fin n=>g) (μ:=fun _=>μ) fun _=>hg
  rw [←ofReal_integral_norm_eq_lintegral_enorm h]
  simp_rw [norm_prod,block_prod μ (fun a=>‖g a‖)]

theorem tensor_int (hm:Measurable g) (hg:Integrable g μ):
    Integrable (Config.tensor g) (cloud μ):=by
  have h:=compoundPoisson_exponential_series (μ.real univ) (∫ x,‖g x‖ ∂μ)
  refine ⟨(Config.tensor_m hm).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,cloud,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul,lintegral_map (Config.tensor_m hm).enorm (array_m _),
    Config.array_tensor,block_norm μ hg,←ENNReal.ofReal_mul (wp μ _)]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (wp μ n)
    (pow_nonneg (integral_nonneg fun a=>norm_nonneg (g a)) n)) h.summable]
  exact ENNReal.ofReal_lt_top

theorem tensor_series (hm:Measurable g) (hg:Integrable g μ):
    (∫ w,Config.tensor g w ∂cloud μ)=∑' n,weight μ n • (∫ x,g x ∂μ)^n:=by
  rw [cloud,integral_sum_measure (tensor_int μ hm hg)]
  refine tsum_congr fun n=>?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (wp μ _),
    integral_map (array_m _).aemeasurable (Config.tensor_m hm).aestronglyMeasurable]
  simp_rw [Config.array_tensor,block_prod μ g]

theorem tensor_complex {f:A→ℂ} (hm:Measurable f) (hg:Integrable f μ):
    (∫ w,Config.tensor f w ∂cloud μ)=Complex.exp (∫ x,f x-1 ∂μ):=by
  rw [tensor_series μ hm hg,integral_sub hg (integrable_const _),integral_const,
    sub_eq_add_neg,add_comm,Complex.exp_add,Complex.real_smul, mul_one,←Complex.ofReal_neg,
    ←Complex.ofReal_exp,Complex.exp_eq_exp_ℂ,←(NormedSpace.expSeries_div_hasSum_exp ℂ _).tsum_eq,
    ←tsum_mul_left]
  refine tsum_congr fun n=>?_
  rw [Complex.real_smul,weight,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem tensor_real {f:A→ℝ} (hm:Measurable f) (hg:Integrable f μ):
    (∫ w,Config.tensor f w ∂cloud μ)=exp (∫ x,f x-1 ∂μ):=by
  rw [tensor_series μ hm hg,integral_sub hg (integrable_const _),integral_const,smul_eq_mul,mul_one,
    sub_eq_add_neg,add_comm,←(compoundPoisson_exponential_series (μ.real univ) _).tsum_eq]
  rfl


end UV.Flight
