import UV.ZeroFieldBands
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Expand the actual Landau integral in the bounded normal multiplier. For any smaller clock radius the positive series is dominated by the heat kernel at a strictly positive clock. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy
open scoped ENNReal Topology InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000

variable {M t b x y : ℝ}

def poisson (M t : ℝ) (n : ℕ) (x : ℝ) :=
  exp (-(t*M)*x)*((t*x)^n/(n.factorial:ℝ))

def moment (B : Band b) (M t : ℝ) (n : ℕ) :=
  B.scale * ∫ x,poisson M t n x ∂B.μ

theorem poisson_nn (M : ℝ) (ht : 0<t) (hx : 0≤x) (n : ℕ) :
    0≤poisson M t n x := by
  unfold poisson
  positivity

theorem poisson_sum (M t x y : ℝ) :
    HasSum (fun n => y^n*poisson M t n x) (exp (-(t*(M-y))*x)) := by
  have hs : HasSum (fun n : ℕ => (y*(t*x))^n/(n.factorial:ℝ)) (exp (y*(t*x))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have h := hs.mul_left (exp (-(t*M)*x))
  rw [←exp_add,show -(t*M)*x+y*(t*x)= -(t*(M-y))*x by ring] at h
  refine h.congr_fun ?_
  intro n
  unfold poisson
  rw [mul_pow]
  ring

theorem moment_nn (B : Band b) (M : ℝ) (ht : 0<t) (n : ℕ) :
    0≤moment B M t n := by
  apply mul_nonneg B.positive.le
  exact integral_nonneg_of_ae (B.support.mono fun _ hx => poisson_nn M ht hx n)

theorem poisson_integral (B : Band b) (ht : 0<t) (hy : |y|<M) :
    HasSum (fun n => ∫ x,y^n*poisson M t n x ∂B.μ) (∫ x,exp (-(t*(M-y))*x) ∂B.μ) := by
  apply hasSum_integral_of_dominated_convergence
    (fun n x => |y|^n*poisson M t n x)
  · intro n
    unfold poisson
    fun_prop
  · intro n
    filter_upwards [B.support] with x hx
    rw [norm_mul,Real.norm_of_nonneg (poisson_nn _ ht hx _),norm_pow,Real.norm_eq_abs]
  · exact .of_forall fun x => (poisson_sum M t x |y|).summable
  · simp_rw [(poisson_sum M t _ |y|).tsum_eq]
    exact B.finite _ (mul_pos ht (sub_pos.mpr hy))
  exact .of_forall fun x => poisson_sum M t x y

theorem moment_sum (B : Band b) (ht : 0<t) (hy : |y|<M) :
    HasSum (fun n => y^n*moment B M t n) (scalarMagneticDiagonal b (t*(M-y))) := by
  have h := (poisson_integral B ht hy).mul_left B.scale
  rw [B.value _ (mul_pos ht (sub_pos.mpr ((le_abs_self _).trans_lt hy)))] at h
  apply h.congr_fun
  intro n
  rw [moment,integral_const_mul]
  ring

def momentLoss (b M t : ℝ) (n : ℕ) :=
  moment (horizontal 0) M t n-moment (horizontal b) M t n

theorem loss_sum (b : ℝ) (ht : 0<t) (hy : |y|<M) :
    HasSum (fun n => y^n*momentLoss b M t n) (scalarMagneticLoss b (t*(M-y))) := by
  simp only [momentLoss,mul_sub (y^_),scalarMagneticLoss]
  exact (moment_sum (horizontal 0) ht hy).sub (moment_sum (horizontal b) ht hy)

end UV.HorizontalField
