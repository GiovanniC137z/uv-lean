import UV.ScalarRoutingDefect
import UV.VariationFinishBRST

/-! The fixed-null mass rotation. The half logarithm contributes
one quarter of the trace of GC−GVGV at quadratic order. Only
the two mass labels in the one-insertion trace are symmetrized. -/
noncomputable section
namespace UV.ScalarRouting
open Matrix MeasureTheory UV.VariationFinish
open scoped RealInnerProductSpace

theorem second_trace {R : Type*} [Ring R] (d : CoreVariation R)
    (A G V Z : R) (tr : R →+ ℝ) (hi : G*A = 1) (hj : A*G = 1)
    (hv : d.d A = V) (hz : d.d V = Z) :
    tr (d.d (G*V)) = tr (G*Z - G*V*G*V) := by
  have h1 : d.d 1 = 0 := by
    have ht := d.product 1 1
    simp only [mul_one,one_mul] at ht
    exact (add_left_cancel (show d.d 1+ d.d 1=d.d 1+0 by
      rw [add_zero];exact ht.symm))
  have ht := d.product G A
  rw [hi,h1,hv] at ht
  have hd : d.d G = -(G*V*G) := by
    rw [←mul_one (d.d G),←hj,←mul_assoc,eq_neg_of_add_eq_zero_left ht.symm,neg_mul]
  rw [d.product,hd,hz,neg_mul,sub_eq_add_neg,add_comm]

theorem one_trace (q : Q) (h : q≠0) : (P q).trace = 3 := by
  have ht : unit q ⬝ᵥ unit q = ⟪unit q,unit q⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  rw [P,trace_sub,trace_one,trace_vecMulVec,ht,real_inner_self_eq_norm_sq,normalized h]
  norm_num

def comm (s r j : ℝ) := s*j - j*r
def second (s r j : ℝ) := comm s r j * (-j) - j * comm r s (-j)

def contact (s r j : ℝ) (p q : Q) :=
  ((C s q).trace*second s r j + (C r q).trace*second r s (-j))/2 -
     comm s r j*comm r s (-j)*(C s q*C r (q+p)).trace

def density (s r j : ℝ) (p q : Q) :=
  |comm s r j|^2 / (‖q‖^2+s) *
     (3/(‖q‖^2+r) - (P q * P (q+p)).trace/(‖q+p‖^2+r))

theorem rotation {s r : ℝ} (hs : 0<s) (hr : 0<r) (j : ℝ) (p q : Q) (hq : q≠0) :
    contact s r j p q = density s r j p q := by
  simp only [contact,density,C,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    smul_eq_mul,one_trace q hq,sq_abs,comm,second]
  field_simp
  ring


theorem density_integrable {s r : ℝ} (hs : 0<s) (hr : 0<r) (j : ℝ) (p : Q) :
    Integrable (density s r j p) := by
  let U := fun q => defect p q/((‖q‖^2+s)*(‖q+p‖^2+r))
  have hi : Integrable U := by
    refine (extra_int hr p).1.mono' (by
      apply Measurable.aestronglyMeasurable; unfold U defect unit; fun_prop) ?_
    filter_upwards [ae_good p] with q h
    have hn := (defect_bound p q h.1 h.2).1
    have hq := norm_pos_iff.mpr h.1
    unfold U extra
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hn (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs.le) (by positivity))
  apply ((((tail hs.le hr p).const_mul 3).add hi).const_mul (|comm s r j|^2)).congr
  filter_upwards [ae_good p] with q h
  simp only [Pi.add_apply,U,delta,density,transverse_trace h.1 h.2,defect]
  field_simp
  ring

theorem rotation_integral (J : ℝ → ℝ → ℝ) (ρ : Measure ℝ)
    (hs : ∀ᵐ s ∂ρ,0<s) (p : Q) :
    4*(∫ s, ∫ r, (∫ q,contact s r (J s r) p q)/(2*Real.pi)^4/4 ∂ρ ∂ρ) =
      (∫ s, ∫ r, (∫ q,density s r (J s r) p q)/(2*Real.pi)^4 ∂ρ ∂ρ) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs] with s h
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs] with r g
  rw [mul_div_cancel₀ _ (by norm_num)]
  congr 1
  apply integral_congr_ae
  have hx : ∀ᵐ q : Q,q≠0 := by simp [ae_iff]
  filter_upwards [hx] with q k
  exact rotation h g _ _ _ k

end UV.ScalarRouting
