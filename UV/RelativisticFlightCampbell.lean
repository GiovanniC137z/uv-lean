import UV.RelativisticFlightConfig

/-! Campbell's formula without dividing by the mass of a bin. It includes the zero-intensity case. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {A:Type} [MeasurableSpace A] [Zero A] (μ:Measure A) [IsFiniteMeasure μ]

omit [Zero A] in
theorem block_total {g:A→ℝ≥0∞} (h:Measurable g) (n:ℕ):
    (∫⁻ x,∑ i,g (x i) ∂block μ (n+1))=(n+1:ℝ≥0∞)*(μ univ)^n*(∫⁻ a,g a ∂μ):=by
  have e (i:Fin (n+1)):(∫⁻ x,g (x i) ∂block μ (n+1))=(μ univ)^n*(∫⁻ a,g a ∂μ):=by
    change (∫⁻ x,g (Function.eval i x) ∂Measure.pi (fun _:Fin (n+1)=>μ))=_
    rw [←lintegral_map h (measurable_pi_apply i),Measure.pi_map_eval,lintegral_smul_measure]
    simp [Finset.card_erase_of_mem]
  rw [lintegral_finset_sum (f:=fun i (x:Fin (n+1)→A)=>g (x i)) _ (fun i _=>h.comp (measurable_pi_apply i))]
  simp [e,mul_assoc]

omit [Zero A] [IsFiniteMeasure μ] in
theorem weight_succ (n:ℕ):
    ENNReal.ofReal (weight μ (n+1))*(n+1:ℝ≥0∞)=ENNReal.ofReal (weight μ n):=by
  have e:weight μ (n+1)*(n+1:ℝ)=weight μ n:=by
    unfold weight
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [←e,ENNReal.ofReal_mul (wp μ _)]
  simp [ENNReal.ofReal_add]

theorem campbell {g:A→ℝ≥0∞} (h:Measurable g):
    (∫⁻ w,Config.total g w ∂cloud μ)=∫⁻ a,g a ∂μ:=by
  have e:μ univ=ENNReal.ofReal (μ.real univ):=(ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have one:(∑' n,ENNReal.ofReal (weight μ n)*(μ univ)^n)=1:=by
    have a:=compoundPoisson_exponential_series (μ.real univ) (μ.real univ)
    simp_rw [e,←ENNReal.ofReal_pow measureReal_nonneg,←ENNReal.ofReal_mul (wp μ _)]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (wp μ n) (by positivity)) a.summable]
    unfold weight
    rw [a.tsum_eq]
    simp
  rw [cloud,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,lintegral_map (Config.total_m h) (array_m _),Config.array_total]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,lintegral_zero,smul_eq_mul,mul_zero,zero_add]
  simp_rw [block_total μ h,←mul_assoc,weight_succ]
  rw [ENNReal.tsum_mul_right,one,one_mul]


end UV.Flight
