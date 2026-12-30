import UV.MidpointEvenReturn
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The actual two half-line integrals on the positive heat axis, for an
arbitrary L² spectral datum. Here k is the normal angular frequency. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace UV.NormalSew

variable {g : ℝ → ℂ} {u : ℝ}

def weight (u k : ℝ) : ℝ := exp (-u*k^2)
def plane (u : ℝ) (g : ℝ → ℂ) (y k : ℝ) : ℂ :=
  Complex.exp ((↑(y*k) : ℂ)*Complex.I) * ((weight u k : ℂ)*g k)

/-- Inverse angular-frequency transform of the prepared datum. -/
def heat (u : ℝ) (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  (↑((√(2*π))⁻¹) : ℂ) * ∫ k, plane u g y k

theorem envelope (hu : 0 < u) (hg : MemLp g 2 volume) (n : ℕ) :
    Integrable (fun k => |k|^n * weight u k * ‖g k‖) := by
  have hw : MemLp (fun k : ℝ => |k|^n * weight u k) 2 volume := by
    have hm : Continuous (fun k : ℝ => |k|^n * weight u k) := by unfold weight; fun_prop
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    have h := (integrable_rpow_mul_exp_neg_mul_sq (show 0 < 2*u by positivity)
      (s := ((n*2:ℕ):ℝ)) (by have := Nat.cast_nonneg (α:=ℝ) (n*2); linarith)).norm
    refine h.congr (ae_of_all _ fun k => ?_)
    simp only [Real.norm_eq_abs,weight,abs_mul,abs_of_pos (exp_pos _),Real.rpow_natCast,abs_pow,
      abs_abs,pow_mul,mul_pow,← Real.exp_nat_mul]
    push_cast
    ring_nf
  exact hw.integrable_mul hg.norm

theorem plane_norm (u : ℝ) (g : ℝ → ℂ) (y k : ℝ) :
    ‖plane u g y k‖ = weight u k * ‖g k‖ := by
  unfold plane
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ weight u k from (exp_pos _).le)]

theorem plane_integrable (hu : 0 < u) (hg : MemLp g 2 volume) (y : ℝ) :
    Integrable (plane u g y) := by
  apply (envelope hu hg 0).mono'
  · have h := hg.1
    unfold plane weight
    fun_prop
  exact ae_of_all _ fun k => by simp [plane_norm]

theorem heat_deriv (hu : 0 < u) (hg : MemLp g 2 volume) (y : ℝ) :
    HasDerivAt (heat u g) ((↑((√(2*π))⁻¹) : ℂ) *
      ∫ k : ℝ, Complex.I * k * plane u g y k) y := by
  let d := fun z (k : ℝ) => Complex.I * k * plane u g z k
  apply HasDerivAt.const_mul
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=plane u g) (F':=d)
    (bound := fun k => |k| * weight u k * ‖g k‖) (μ:=volume) (x₀:=y) zero_lt_one
    (Eventually.of_forall fun z => (plane_integrable hu hg z).1)
    (plane_integrable hu hg y) _ _ _ _).2
  · have h := (plane_integrable hu hg y).1
    unfold d
    fun_prop
  · refine ae_of_all _ fun k z _ => ?_
    simp [d,plane_norm,mul_assoc]
  · simpa only [pow_one] using envelope hu hg 1
  · refine ae_of_all _ fun k z _ => ?_
    have h := (((hasDerivAt_id' z).mul_const k).ofReal_comp.mul_const Complex.I).cexp.mul_const
      ((weight u k : ℂ)*g k)
    convert h using 1
    simp [d,plane]
    ring

theorem split (f : ℝ → ℂ) (hi : Integrable f) :
    (∫ k, f k) = ∫ k in Ioi 0, f k + f (-k) := by
  rw [integral_add hi.integrableOn hi.comp_neg.integrableOn,integral_comp_neg_Ioi,
    neg_zero,add_comm,intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]

/-- The value uses the even part and the normal derivative the odd part.
Both displays use exactly the same Fourier normalization. -/
theorem two_boundary_integrals (hu : 0 < u) (hg : MemLp g 2 volume) :
    heat u g 0 = (↑((√(2*π))⁻¹) : ℂ) *
      (∫ k in Ioi (0:ℝ), (weight u k : ℂ)*(g k + g (-k))) ∧
    deriv (heat u g) 0 = (↑((√(2*π))⁻¹) : ℂ) *
      (∫ k in Ioi (0:ℝ), (weight u k : ℂ)*Complex.I*k*(g k - g (-k))) := by
  constructor
  · rw [heat,split _ (plane_integrable hu hg 0)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k _
    simp [plane,weight,mul_add]
  · have hi : Integrable (fun k : ℝ => Complex.I * k * plane u g 0 k) := by
      apply (envelope hu hg 1).mono'
      · have h := (plane_integrable hu hg 0).1
        fun_prop
      exact ae_of_all _ fun k => by simp [plane_norm,mul_assoc]
    rw [(heat_deriv hu hg 0).deriv,split _ hi]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k _
    simp [plane,weight]
    ring

end UV.NormalSew
