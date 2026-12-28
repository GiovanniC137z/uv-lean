import UV.OpticalEndpointHopDiagonal
import UV.MovingAngularNovClosure

/-! Product of the two time norms prior to the nonseparable angular insertion. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product
open UV.MovingChargedDepth
variable {T:ℝ} {Ω:Type} [MeasurableSpace Ω]

def edgePrice (T:ℝ) (f g:ℝ→ℂ) :=
  sqrt (∫ t,‖f t‖^2 ∂times T) * sqrt (∫ t,‖g t‖^2 ∂times T)

theorem edge_nn (T:ℝ) (f g:ℝ→ℂ) : 0≤edgePrice T f g :=
  mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem edge_meas (T:ℝ) {f g:Ω→ℝ→ℂ}
    (a:Measurable (Function.uncurry f)) (b:Measurable (Function.uncurry g)) :
    Measurable (fun x=>edgePrice T (f x) (g x)) := by
  have m (u:Ω→ℝ→ℂ) (h:Measurable (Function.uncurry u)) :
      Measurable (fun x=>sqrt (∫ t,‖u x t‖^2 ∂times T)) :=
    ((h.norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
      (ν:=times T)).measurable.sqrt
  exact (m f a).mul (m g b)

theorem edge_square (T:ℝ) (f g:ℝ→ℂ) :
    edgePrice T f g ^ 2 = (∫ t,‖f t‖^2 ∂times T)*(∫ t,‖g t‖^2 ∂times T) := by
  rw [edgePrice,mul_pow,sq_sqrt (integral_nonneg fun _=>sq_nonneg _),
    sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]

theorem edge_pay {f g:ℝ→ℂ} (p : proper f) (q : proper g)
    {a b : ℝ→ℝ≥0∞} (h : ∀ᵐ t ∂times T, ‖f t‖ₑ^2≤a t) (k : ∀ᵐ t ∂times T, ‖g t‖ₑ^2≤b t) :
    ‖(edgePrice T f g:ℂ)‖ₑ ≤ root ((∫⁻ t,a t ∂times T)*(∫⁻ t,b t ∂times T)) := by
  apply root_le
  refine le_trans ?_ (mul_le_mul' (square_real p h) (square_real q k))
  rw [←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (edge_nn ..),
    ←ENNReal.ofReal_pow (edge_nn ..),edge_square,ENNReal.ofReal_mul (integral_nonneg fun _=>sq_nonneg _)]

theorem edge_constant (ht:0<T) {f g:ℝ→ℂ} {a b:ℝ} (ha:0≤a) (hb:0≤b)
    (u:∀ t,‖f t‖≤a) (v:∀ t,‖g t‖≤b) :
    edgePrice T f g≤T*(a*b) := by
  have p {l:ℝ→ℂ} {c:ℝ} (h:∀ t,‖l t‖≤c) :
      (∫ t,‖l t‖^2 ∂times T)≤T*c^2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
      (integrable_const (μ:=times T) (c^2)) (ae_of_all _ fun t=>pow_le_pow_left₀ (norm_nonneg _) (h t) _)).trans_eq ?_
    rw [integral_const,Measure.real,times,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal ht.le,smul_eq_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [edge_square]
  exact (mul_le_mul (p u) (p v) (integral_nonneg fun _=>sq_nonneg _) (by positivity)).trans_eq (by ring)

end Product

end UV.OpticalMoment
