import UV.NormalWhiteLinear
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional transverse Wiener integral against the independent
pinned component. On unit time the pin subtracts the constant
projection from the isonormal signal, and heat duration contributes
the factor √(2T). -/
noncomputable section
namespace UV.ExcPinned
open MeasureTheory Set Real UV.NormalCovariance UV.SlabPhoton
open scoped RealInnerProductSpace

abbrev tm := volume.restrict (Ioc (0:ℝ) 1)
abbrev Space := Lp ℝ 2 tm

local instance : IsProbabilityMeasure tm where
  measure_univ := by simp [tm]

def center (f : ℝ → ℝ) (u : ℝ) := f u - ∫ t, f t ∂tm

variable {f : ℝ → ℝ}

theorem pin_mem (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) : MemLp (center f) 2 tm := by
  apply MemLp.of_bound (by unfold center; fun_prop) (1 + |∫ t, f t ∂tm|)
  filter_upwards with u
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add_right (hb u) _)

theorem fin (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) : Integrable f tm := by
  apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs]
  exact hb u

theorem center_norm (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) :
    ‖(pin_mem hf hb).toLp (center f)‖^2 = (∫ t, f t ^ 2 ∂tm) - (∫ t, f t ∂tm)^2 := by
  have h := fin hf hb
  have hs : Integrable (fun t => f t ^ 2) tm := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hb _)
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  let a := ∫ t, f t ∂tm
  trans ∫ t, f t ^ 2 - f t*(2*a) + a^2 ∂tm
  · apply integral_congr_ae
    filter_upwards [(pin_mem hf hb).coeFn_toLp] with t ht
    rw [ht,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    dsimp only [center,a]
    ring
  · rw [integral_add (show Integrable (fun t => f t ^ 2 - f t*(2*a)) tm from hs.sub (h.mul_const _)) (integrable_const _),
      integral_sub hs (h.mul_const _),integral_mul_const,integral_const,show tm.real univ = 1 by simp,one_smul]
    dsimp only [a]
    ring

variable {I : Type} (B : HilbertBasis I ℝ Space)

def Wiener (T : ℝ) (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) :=
  realise B (√(2*T) • (pin_mem hf hb).toLp (center f))

theorem isometry {T : ℝ} (hT : 0<T) (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) :
    (∫ z, Wiener B T hf hb z ^ 2 ∂white I) =
      2*T*((∫ t, f t ^ 2 ∂tm) - (∫ t, f t ∂tm)^2) := by
  simp only [Wiener,sq]
  rw [second,real_inner_self_eq_norm_sq,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,sq_sqrt (by positivity),center_norm hf hb]
  simp only [sq]


def current (T : ℝ) (θ : ℝ → ℝ) (ht : Measurable θ) (z : I → ℝ) :=
  (↑(Wiener B T (measurable_cos.comp ht) (fun _ => abs_cos_le_one _) z):ℂ) +
  Complex.I * ↑(Wiener B T (measurable_sin.comp ht) (fun _ => abs_sin_le_one _) z)

theorem current_width {T : ℝ} (hT : 0<T) (θ : ℝ → ℝ) (ht : Measurable θ) :
    (∫ z, ‖current B T θ ht z‖^2 ∂white I) =
      2*T*(1-∫ u, ∫ v, cos (θ u - θ v) ∂tm ∂tm) := by
  let c := cos ∘ θ
  let s := sin ∘ θ
  have mc : Measurable c := measurable_cos.comp ht
  have ms : Measurable s := measurable_sin.comp ht
  have bc : ∀ t, |c t| ≤ 1 := fun _ => abs_cos_le_one _
  have bs : ∀ t, |s t| ≤ 1 := fun _ => abs_sin_le_one _
  have ic := fin mc bc
  have is := fin ms bs
  have angle (u : ℝ) : (∫ v, cos (θ u - θ v) ∂tm) =
      c u * (∫ v,c v ∂tm) + s u * (∫ v,s v ∂tm) := by
    simp_rw [cos_sub]
    change (∫ v, c u*c v+s u*s v ∂tm) = _
    rw [integral_add (ic.const_mul _) (is.const_mul _),integral_const_mul,integral_const_mul]
  have pair : (∫ t,c t^2 ∂tm) + (∫ t,s t^2 ∂tm) = 1 := by
    rw [←integral_add (fin (mc.pow_const 2) (fun t => by
      rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (bc _)))
      (fin (ms.pow_const 2) (fun t => by
        rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (bs _)))]
    simp [c,s,cos_sq_add_sin_sq]
  let C := Wiener B T mc bc
  let S := Wiener B T ms bs
  have eq (z : I → ℝ) : ‖current B T θ ht z‖^2 = C z ^ 2 + S z ^ 2 := by
    change ‖(↑(C z):ℂ) + Complex.I * ↑(S z)‖^2 = _
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  simp_rw [eq,angle]
  rw [integral_add (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable C) |>.mp (Lp.memLp C))
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable S) |>.mp (Lp.memLp S)),
    integral_add (ic.mul_const _) (is.mul_const _),integral_mul_const,integral_mul_const]
  unfold C S
  rw [isometry B hT mc bc,isometry B hT ms bs]
  linear_combination 2*T*pair

end UV.ExcPinned
