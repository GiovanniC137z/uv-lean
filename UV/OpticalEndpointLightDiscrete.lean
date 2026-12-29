import UV.OpticalEndpointLightTerms

/-! Discrete oscillator comparison. The magnetic square cannot decrease the cost of placing a vector one level higher. The cross term is paid for by a telescoping weighted square. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem link_nn (n:ℕ):0≤link n:=mul_nonneg (amp_nn _) (amp_nn _)
theorem link_step (n:ℕ):
    0≤link (n+1)-link n ∧
    (link (n+1)-link n)^2≤(((n:ℝ)+2)/((n:ℝ)+1))*(((n:ℝ)+2)/((n:ℝ)+3)):=by
  let a:=amp (n+1)
  let b:=amp (n+2)
  let c:=amp (n+3)
  have x:a^2=(n:ℝ)+1:=by simp [a,amp_sq]
  have y:b^2=(n:ℝ)+2:=by simp [b,amp_sq]
  have z:c^2=(n:ℝ)+3:=by simp [c,amp_sq]
  have p:0<a:=sqrt_pos.mpr (by positivity)
  have q:0<b:=sqrt_pos.mpr (by positivity)
  have s:0<c:=sqrt_pos.mpr (by positivity)
  have eq:link (n+1)-link n=b*(c-a):=by change b*c-a*b=_;ring
  have k:a≤c:=by nlinarith only [x,z,p,s]
  have t:0≤c-a:=sub_nonneg.mpr k
  rw [eq]
  refine ⟨by positivity,?_⟩
  have w:c+a≥2*b*(a*c)/b^2:=by
    have h:a+c≤2*b:=by nlinarith only [x,y,z,sq_nonneg (a-c),p,q,s]
    have j:2*(a*c)≤b*(a+c):=by nlinarith only [sq_nonneg (a-c),mul_le_mul_of_nonneg_right h (add_pos p s).le]
    rw [ge_iff_le,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left j q.le]
  have o:(c-a)*a*c≤b:=by
    have i:=mul_le_mul_of_nonneg_left (show _≤_ from (div_le_iff₀ (by positivity)).mp w) t
    have e:(c-a)*(c+a)=2:=by nlinarith only [x,z]
    apply le_of_mul_le_mul_left _ (show 0<2*b by positivity)
    linear_combination i+ b^2*e
  rw [←x,←y,←z,div_mul_div_comm,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) o 2) (sq_nonneg b) using 1
  ring

theorem exchange_price (n:ℕ) {a b c:ℝ} (h:c≤a*b):
    2*(link (n+1)-link n)*c≤(((n:ℝ)+2)/((n:ℝ)+1))*a^2+(((n:ℝ)+2)/((n:ℝ)+3))*b^2:=by
  obtain ⟨z,s⟩:=link_step n
  let d:=link (n+1)-link n
  let r:=((n:ℝ)+2)/((n:ℝ)+1)
  have p:0<r:=by unfold r;positivity
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0≤2*(link (n+1)-link n))).trans ?_
  apply le_of_mul_le_mul_left _ p
  change r*(2*d*(a*b))≤r*(r*a^2+_*b^2)
  change d^2≤r*_ at s
  nlinarith only [sq_nonneg (r*a-d*b),mul_le_mul_of_nonneg_right s (sq_nonneg b)]

end Mode

end UV.RadialLight
