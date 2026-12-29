import UV.MagneticConversionClusterDecay

/-! All fixed inverse polynomial envelopes in each incidence, prior to spatial momentum conservation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]


theorem exp_pay {z:ℝ} (h:0≤z) (n:ℕ):
    (1+z)^n*((1+z)*exp (-z))≤(n+1).factorial*exp 1:=by
  rw [←mul_assoc,←pow_succ,show -z=-(1+z)+1 by ring,exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (gamma_exp (by positivity) _) (exp_pos _).le

theorem scaled_weight {w t:ℝ} (h:0<w) (a:0≤t) {d:ℕ} (b:0<d):
    1+t≤2*(1+w⁻¹)*(1+(w*t)^d):=by
  have p:1+t≤(1+w⁻¹)*(1+w*t):=by
    field_simp
    nlinarith [show 0≤w^2*t by positivity]
  have q:1+w*t≤2*(1+(w*t)^d):=by
    rcases le_total (w*t) 1 with k|k
    · linarith [show 0≤(w*t)^d by positivity]
    have e:=pow_le_pow_right₀ k (show 1≤d from b)
    rw [pow_one] at e
    linarith
  exact p.trans ((mul_le_mul_of_nonneg_left q (by positivity)).trans_eq (by ring))

theorem weight_power {w t:ℝ} (h:0<w) (a:0≤t) {d:ℕ} (b:0<d) (n:ℕ):
    (1+t)^n*((1+(w*t)^d)*exp (-((w*t)^d)))≤
      (2*(1+w⁻¹))^n*((n+1).factorial*exp 1):=by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (scaled_weight h a b) n) (by positivity)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_pay (by positivity) _) (by positivity)


end Cluster
end UV.Conversion
