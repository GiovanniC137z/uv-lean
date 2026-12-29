import UV.MagneticConversionVector

/-! A positive, convergent expansion at the maximum width. The label n is a summation index, not a cutoff. Polynomial envelopes remain uniform at all spatial momenta. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000



def decay (n:ℕ) (d:ℝ):=Real.exp (-d)*(d^n/n.factorial)
theorem decay_pos (n:ℕ) {d:ℝ} (p:0≤d):0≤decay n d:=by unfold decay;positivity
theorem decay_sum (d t:ℝ):HasSum (fun n=>t^n*decay n d) (Real.exp (-(1-t)*d)):=by
  have e:HasSum (fun n:ℕ=>(t*d)^n/n.factorial) (Real.exp (t*d)):=by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  rw [show -(1-t)*d= -d+t*d by ring,Real.exp_add]
  convert e.mul_left (Real.exp (-d)) using 1
  funext n;rw [decay,mul_pow];ring

theorem decay_one (n:ℕ) {d:ℝ} (p:0≤d):decay n d≤1:=by
  unfold decay
  refine (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp d p n) (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem decay_step (n:ℕ) (d:ℝ) : d*decay n d=(n+1:ℝ)*decay (n+1) d:=by
  unfold decay
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
  field_simp

theorem decay_bound {d:ℝ} (p:0≤d) (j n:ℕ):
    (1+d)^j*decay n d≤(n+j+1:ℝ)^j:=by
  induction j generalizing n with
  | zero=>simpa using decay_one n p
  | succ j ih=>
    rw [pow_succ,pow_succ,Nat.cast_add_one]
    have h:(1+d)^j*decay n d≤(n+(j+1)+1:ℝ)^j:=
      (ih n).trans (pow_le_pow_left₀ (by positivity) (by linarith) j)
    have a:=(ih (n+1))
    rw [Nat.cast_add_one,show ((n:ℝ)+1+j+1)=(n:ℝ)+(j+1)+1 by ring] at a
    have b:=mul_le_mul_of_nonneg_left a (show (0:ℝ)≤n+1 by positivity)
    have c:=mul_le_mul_of_nonneg_left (show (n:ℝ)+2≤n+(j+1)+1 by linarith [Nat.cast_nonneg (α:=ℝ) j])
      (show 0≤(n+(j+1)+1:ℝ)^j by positivity)
    linarith only [h,b,c,congrArg ((1+d)^j*·) (decay_step n d)]

def cost (n:ℕ):=(n+1:ℝ)^5
def fee (n:ℕ):=1/(n+1:ℝ)^7

theorem cost_pos (n:ℕ):0<cost n:=by unfold cost;positivity
theorem fee_pos (n:ℕ):0<fee n:=by unfold fee;positivity
theorem bill:Summable (fun n=>fee n*cost n):=by
  have s:Summable (fun n:ℕ=>1/((n+1:ℕ):ℝ)^2):=
    (summable_nat_add_iff (f:=fun n:ℕ=>1/(n:ℝ)^2) 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide))
  refine s.congr fun n=>?_
  unfold fee cost;rw [Nat.cast_add_one];field_simp

theorem kernel_bound {d:ℝ} (p:0≤d) (n:ℕ):
    (1+d)^5*decay n d≤6^5*cost n:=by
  refine (decay_bound p 5 n).trans ?_
  unfold cost
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num;linarith [Nat.cast_nonneg (α:=ℝ) n]) _


end UV.Conversion
