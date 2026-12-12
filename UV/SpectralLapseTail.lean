import UV.SymmetricExchange
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Control of the upper half of the fixed-lapse logarithmic integral.
The change of variables has derivative at least one half, uniformly in a. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.SpectralLapse

theorem integral_sech :
    Integrable (fun v : ℝ => 1/cosh v) ∧ (∫ v : ℝ, 1/cosh v) = π := by
  have im : exp '' Set.univ = Ioi (0:ℝ) := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩; exact exp_pos _
    · intro hy; exact ⟨log y,Set.mem_univ _,exp_log hy⟩
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn
    (fun t => (1+t^2)⁻¹)
  rw [im,setIntegral_univ,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero] at h
  have eq : (∫ v : ℝ,1/cosh v)=π := by
    calc
      _ = 2 * ∫ x : ℝ, |exp x| • (1+exp x^2)⁻¹ := by
        rw [←integral_const_mul]
        apply integral_congr_ae
        refine ae_of_all _ (fun x => ?_)
        dsimp only
        rw [Real.cosh_eq,exp_neg,abs_of_pos (exp_pos _),smul_eq_mul]
        have := exp_pos x
        field_simp
        ring
      _ = π := by rw [←h]; ring
  exact ⟨Integrable.of_integral_ne_zero (eq.symm ▸ pi_ne_zero),eq⟩

def shift (a y : ℝ) := y-(1/2)*log (y/a)

private theorem shift_derivative {a y : ℝ} (ha : 0<a) (hy : 1<y) :
    HasDerivAt (shift a) (1-1/(2*y)) y := by
  have pos : 0<y := by linarith
  unfold shift
  convert (hasDerivAt_id' y).sub ((((hasDerivAt_id' y).div_const a).log
    (div_pos pos ha).ne').const_mul (1/2)) using 1
  field_simp

private theorem shift_lower {y : ℝ} (hy : 1<y) : 1/2 ≤ 1-1/(2*y) := by
  have pos : 0<y := by linarith
  field_simp
  linarith

theorem logarithmic_tail {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun y => 1/(sqrt y*cosh (shift a y))) (Ioi 1) ∧
    1/(2*sqrt a) * (∫ y in Ioi (1:ℝ), 1/(sqrt y*cosh (shift a y))) ≤ π/sqrt a := by
  let f := fun v => 1/cosh v
  let g := fun y => |1-1/(2*y)| • f (shift a y)
  have hd (y) (hy : y∈Ioi 1) := (shift_derivative (y:=y) ha hy).hasDerivWithinAt (s:=Ioi (1:ℝ))
  have inj : InjOn (shift a) (Ioi 1) := by
    apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun y hy => (shift_derivative (y:=y) ha hy).continuousAt.continuousWithinAt)
    intro y hy
    have h : 1<y := interior_subset hy
    rw [(shift_derivative ha h).deriv]
    exact lt_of_lt_of_le (by norm_num) (shift_lower h)
  have ig : IntegrableOn g (Ioi 1) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd inj f).mp
      integral_sech.1.integrableOn
  have ug : (∫ y in Ioi 1, g y) ≤ π := by
    rw [show (∫ y in Ioi 1,g y) = ∫ v in shift a '' Ioi 1, f v from
      (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd inj f).symm,
      ←integral_sech.2]
    exact setIntegral_le_integral integral_sech.1 (ae_of_all _ (fun v => by
      have := Real.cosh_pos v; positivity))
  have pt (y : ℝ) (hy : y ∈ Ioi (1:ℝ)) : 1/(sqrt y*cosh (shift a y)) ≤ 2*g y := by
    have hs : 1 ≤ sqrt y := Real.one_le_sqrt.mpr hy.le
    have hp := Real.cosh_pos (shift a y)
    have lo := shift_lower (y:=y) hy
    unfold g f
    rw [smul_eq_mul,abs_of_pos (by linarith : 0<1-1/(2*y))]
    calc
      _ ≤ 1 / cosh (shift a y) := one_div_le_one_div_of_le hp (le_mul_of_one_le_left hp.le hs)
      _ ≤ _ := by rw [←mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hi : IntegrableOn (fun y => 1/(sqrt y*cosh (shift a y))) (Ioi 1) := by
    apply (ig.const_mul 2).mono' (Measurable.aestronglyMeasurable (by unfold shift; fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (by have := cosh_pos (shift a y); positivity)]
    exact pt y hy
  refine ⟨hi,?_⟩
  have bound := setIntegral_mono_on hi (ig.const_mul 2) measurableSet_Ioi pt
  rw [integral_const_mul] at bound
  apply (mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left ug zero_le_two))
    (by positivity : 0≤1/(2*sqrt a))).trans_eq
  ring

end UV.SpectralLapse
