import UV.LocalNormalIndependent
import UV.LocalNormalSublinear

/-! Polynomial moments of a Poisson-smoothed free scalar at the measured local depth, allowing arbitrarily small widths. Both the fourth and eighth moments will be used. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open ProbabilityTheory
local notation "Ga" => (gaussianReal 0 1)
namespace Probe

def sample (m:ℝ) (P:Depth) (z:ℝ × ℝ):ℝ:=√(EqualTime.var m (P.w z.1))*z.2

theorem sample_m (m:ℝ) (P:Depth):Measurable (sample m P):=
  ((EqualTime.var_m m).comp ((show Measurable P.w by unfold Depth.w;fun_prop).comp
    measurable_fst)).sqrt.mul measurable_snd

theorem inverse (P:Depth) (n:ℕ):
    Integrable (fun x:ℝ=>(P.w x)⁻¹^n) Ga:=by
  have h:=(gaussian_polynomial (P.δ/3*n)).const_mul (P.L⁻¹^n)
  apply h.congr
  filter_upwards with x
  rw [Depth.w,rpow_neg (by positivity),mul_inv,inv_inv,mul_pow,
    ←rpow_natCast ((1+x^2)^(P.δ/3)),←rpow_mul (by positivity)]

theorem moment {m:ℝ} (p:0<m) (P:Depth) (n:ℕ):
    Integrable (fun z=>(sample m P z)^(2*n)) ((Ga).prod Ga):=by
  by_cases hn:n=0
  · subst n;simp
  have n0:0<n:=Nat.pos_of_ne_zero hn
  have y:Integrable (fun r:ℝ=>‖r‖^(2*n)) Ga:=
    (memLp_id_gaussianReal' _ (by finiteness)).integrable_norm_pow (p:=2*n) (by positivity)
  have i:=((inverse P (3*n)).const_mul (EqualTime.maj m^n)).mul_prod y
  refine i.mono' ((sample_m _ _).pow_const _).aestronglyMeasurable ?_
  filter_upwards with z
  have h:=EqualTime.pos m (P.w z.1)
  simp only [sample,norm_pow,norm_mul,Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_mul,sq_sqrt h,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ h (EqualTime.bound p (P.w_pos _)).2 _

end Probe
end UV.LocalNormal
