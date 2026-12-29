import UV.MagneticConversionClusterPower
import UV.MagneticConversionClusterWidth

/-! Simultaneous bounds for a heat or Poisson multiplier and its derivative in the measured Gaussian coordinate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial
namespace Depth
variable (P:Depth)

def boosted (n d:ℕ) (t x:ℝ):ℝ:=(1+t)^n*P.attenuation d t x

theorem booster {d:ℕ} (g:0<d) (n:ℕ) {t x:ℝ} (a:0≤t):
    DifferentiableAt ℝ (P.boosted n d t) x ∧
      ‖P.boosted n d t x‖+‖deriv (P.boosted n d t) x‖≤
      (1+d*(P.δ/3))*(2*(1+(P.w x)⁻¹))^n*((n+1).factorial*exp 1):=by
  have h:= (P.attenuation_derivative g t x).const_mul ((1+t)^n)
  refine ⟨h.differentiableAt,?_⟩
  let z:=(P.w x*t)^d
  have w:=P.w_pos x
  have p:0≤z:=by unfold z;positivity
  have q:=P.power
  have e:0≤P.attenuation d t x:=(exp_pos _).le
  unfold boosted
  rw [h.deriv,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,
    Real.norm_of_nonneg e,Real.norm_of_nonneg (by positivity : 0≤(1+t)^n),
    Real.norm_of_nonneg p,Real.norm_of_nonneg (Nat.cast_nonneg d)]
  refine le_trans ?_ (show (1+d*(P.δ/3))*((1+t)^n*((1+z)*exp (-z)))≤_ from
    by rw [mul_assoc (1+d*(P.δ/3)) ((2*(1+(P.w x)⁻¹))^n)];exact
      mul_le_mul_of_nonneg_left (weight_power w a g _) (by positivity))
  change (1+t)^n*exp (-z)+(1+t)^n*(exp (-z)*(d*‖P.slope x‖*z))≤_
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.slope_bound x)
    (Nat.cast_nonneg d)) p) (exp_pos _).le) (by positivity))).trans ?_
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem uniform {d:ℕ} (g:0<d) (n:ℕ):
    ∃ C:ℝ,∃ k:ℕ,0≤C ∧ ∀ t:ℝ,0≤t→∀ r:ℝ,0≤r→∀ x:ℝ,‖x‖≤r→
      DifferentiableAt ℝ (P.boosted n d t) x ∧
      ‖P.boosted n d t x‖+‖deriv (P.boosted n d t) x‖≤C*(1+r)^k:=by
  obtain ⟨D,k,p,e⟩:=P.inverse_polynomial
  have z:=P.power
  refine ⟨(1+d*(P.δ/3))*(2*D)^n*((n+1).factorial*exp 1),k*n,by positivity,
    fun t a r b x v=>?_⟩
  obtain ⟨l,u⟩:=P.booster g n (x:=x) a
  have m:=P.w_pos x
  refine ⟨l,u.trans ?_⟩
  have j:=pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (e r b x v)
    (by norm_num:(0:ℝ)≤2)) n
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j
    (by positivity:0≤1+d*(P.δ/3))) (by positivity)).trans_eq ?_
  rw [pow_mul,mul_pow 2,mul_pow D]
  ring

end Depth
end Cluster
end UV.Conversion
