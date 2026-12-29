import UV.MagneticConversionSingle
import UV.MagneticConversionCross
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Local normal readout at the origin. Spatial translations of the free fields supply all other centers. The chart multiplicities include every remaining particle. -/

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

theorem gaussian_polynomial (b:ℝ):
    Integrable (fun x:ℝ=>(1+x^2)^b) (gaussianReal 0 1):=by
  obtain ⟨n,h⟩:=exists_nat_gt (max b 0)
  obtain ⟨h,p⟩:=max_lt_iff.mp h
  have m:0<n:=by exact_mod_cast p
  have a:Integrable (fun x:ℝ=>‖x‖^(2*n)) (gaussianReal 0 1):=
    (memLp_id_gaussianReal' _ (by finiteness)).integrable_norm_pow (p:=2*n) (by positivity)
  have i:Integrable (fun x:ℝ=>2^n*(1+‖x‖^(2*n))) (gaussianReal 0 1):=
    ((integrable_const (1:ℝ)).add a).const_mul _
  refine i.mono' (show Measurable (fun x:ℝ=>(1+x^2)^b) by fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity),pow_mul,Real.norm_eq_abs,sq_abs]
  refine (rpow_le_rpow_of_exponent_le (by nlinarith) h.le).trans ?_
  rw [rpow_natCast]
  rcases le_total (x^2) 1 with v|v
  · exact (pow_le_pow_left₀ (by positivity) (show 1+x^2≤2 by linarith) n).trans
      (le_mul_of_one_le_right (by positivity) (by simp [show 0≤(x^2)^n by positivity]))
  refine (pow_le_pow_left₀ (by positivity) (show 1+x^2≤2*x^2 by linarith) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

structure Local (K:Core F B) where
  L:ℝ
  length:0<L
  δ:ℝ
  power:0<δ
  chi:Λ→ℝ
  law:MeasurePreserving chi (η.withDensity (Free.weight (B.J K.vac))) (gaussianReal 0 1)

namespace Local
variable (Z:Local K)
def width (x:Λ):=(1+Z.chi x^2)^(-(Z.δ/3))
theorem width_pos (x:Λ):0<Z.width x:=by unfold width;positivity
theorem width_cap (x:Λ):Z.width x≤1:=
  Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith [Z.power])
theorem width_m:Measurable Z.width:=by
  have g:=Z.law.measurable
  unfold width;fun_prop

def relative (k:ℕ):Ratio Λ where
  val x:=Z.width x^k
  m:=Z.width_m.pow_const _
  nn x:=(pow_pos (Z.width_pos x) k).le
  cap x:=pow_le_one₀ (Z.width_pos x).le (Z.width_cap x)
  pos x:=pow_pos (Z.width_pos x) _

def a (x:Λ):=Z.L*Z.width x
def tau (x:Λ):=Z.a x^2
theorem a_pos (x:Λ):0<Z.a x:=mul_pos Z.length (Z.width_pos x)
theorem tau_pos (x:Λ):0<Z.tau x:=pow_pos (Z.a_pos x) _

end Local
end UV.Conversion
