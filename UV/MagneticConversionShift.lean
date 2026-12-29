import UV.MagneticConversionExpansion

/-! The seventh inverse moment of the relative width controls both the heat and Poisson tails. At small width the bound is polynomial. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000



def radiusCost:=Real.exp 1 * ((7:ℕ).factorial:ℝ)

theorem radiusCost_pos:0<radiusCost:=by unfold radiusCost;positivity

theorem radius_estimate {u:ℝ} (p:0<u) (h:u≤1) (n:ℕ):
    (1-u)^n ≤ radiusCost*fee n*(u⁻¹)^7:=by
  have t:(1-u)^n≤(Real.exp (-u))^n:=
    pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith [Real.add_one_le_exp (-u)]) _
  have a:=Real.pow_div_factorial_le_exp ((n+1:ℝ)*u) (by positivity) 7
  rw [div_le_iff₀ (by positivity)] at a
  rw [←Real.exp_nat_mul] at t
  refine t.trans ?_
  have b:=mul_le_mul_of_nonneg_left a (Real.exp_pos (n*(-u):ℝ)).le
  rw [←mul_assoc,←Real.exp_add,show n*(-u)+(n+1:ℝ)*u=u by ring,mul_pow] at b
  have g:=b.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (by positivity))
  unfold radiusCost fee
  field_simp
  rw [mul_neg] at g
  linarith only [g]

def budget (D:ℝ) (n:ℕ):=D^n/n.factorial

theorem budget_sum (D:ℝ):Summable (budget D):=
  (NormedSpace.expSeries_div_hasSum_exp ℝ D).summable

theorem budget_bound {d D:ℝ} (p:0≤d) (q:d≤D) (n:ℕ):decay n d≤budget D n:=by
  unfold decay budget
  exact (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith))).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ p q _) (by positivity))


end UV.Conversion
