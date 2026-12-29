import UV.MagneticConversionGaussian

/-! Every finite inverse power of the measured heat or Poisson ratio is integrable in the vacuum. No deterministic width floor is imposed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η
open ProbabilityTheory
variable {F:Free μ} {B:Chart μ η} {K:Core F B}
namespace Local
variable (Z:Local K)


theorem inverse_power (p n:ℕ) :
    Integrable (fun x=>((Z.relative p).val x)⁻¹ ^ n)
      (η.withDensity (Free.weight (B.J K.vac))):=by
  have e (x:Λ):((Z.relative p).val x)⁻¹^n=(1+Z.chi x^2)^(Z.δ/3*p*n:ℝ):=by
    change ((Z.width x^p)⁻¹)^n=_
    rw [width,Real.rpow_neg (by positivity),←inv_pow,inv_inv,
      Real.rpow_mul_natCast (by positivity),Real.rpow_mul_natCast (by positivity)]
  simp_rw [e]
  have q:=Z.law.integrable_comp_of_integrable (gaussian_polynomial (Z.δ/3*p*n:ℝ))
  exact q

theorem vacuum_fast (p:ℕ):B.Fast (Z.relative p) K.vac:=by
  let w:=B.J K.vac
  let f (x:Λ):=(((Z.relative p).val x)⁻¹)^7
  have h:Integrable (fun x=>‖w x‖^2*f x^2) η:=by
    have m:=Z.inverse_power p (7*2)
    rw [integrable_withDensity_iff_integrable_smul₀' (Free.weight_m _)
      (.of_forall fun _=>ENNReal.ofReal_lt_top)] at m
    simpa only [w,f,Free.weight,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,pow_mul] using m
  let g (x:Λ):=(f x:ℂ)*w x
  have a:AEStronglyMeasurable g η:=by
    have e:Measurable f:=by unfold f;have q:=(Z.relative p).m;fun_prop
    exact (Complex.continuous_ofReal.measurable.comp e).aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)
  have b:MemLp g 2 η:=by
    apply (memLp_two_iff_integrable_sq_norm a).mpr
    simpa only [g,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm] using h
  have q:=radiusCost_pos
  refine ⟨radiusCost*‖b.toLp g‖,by positivity,fun n=>?_⟩
  rw [←B.J.norm_map,mul_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [B.val ((Z.relative p).piece n) K.vac,b.coeFn_toLp] with x e i
  have z:0≤f x:=by have r:=(Z.relative p).pos x;unfold f;positivity
  rw [e,i]
  unfold g
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (((Z.relative p).piece n).nn _),Real.norm_of_nonneg z,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (radius_estimate ((Z.relative p).pos x)
    ((Z.relative p).cap x) n) (norm_nonneg _)


end Local
end UV.Conversion
