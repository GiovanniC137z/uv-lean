import UV.WilsonWienerLengthCoefficient
import UV.WilsonChargeOperatorBound

/-! Absolute summability of the matrix Fourier coefficients of a smooth
periodic lift on the four length axes, including all low frequencies. -/
noncomputable section
namespace UV.WilsonWiener
open MeasureTheory Set Finset Real UnitAddTorus AddCircle
open scoped Matrix.Norms.L2Operator
theorem SmoothLength.summable {F : Symbol} (H : SmoothLength F) :
    Summable (fun k => ‖mFourierCoeff F k‖) := by
  classical
  choose C bd using fun j => H.coeff_power_bound j 8
  let M := ‖mFourierCoeff F 0‖+625*∑ j : Fin 4, |C j|
  have pos := fun (k : Frequency) => Finset.sum_nonneg (s:=univ) (fun j _ => sq_nonneg (k j:ℝ))
  have bound (k : Frequency) : ‖mFourierCoeff F k‖≤M*((wilsonPrincipal 1 0 k)⁻¹)^2 := by
    have p : 0<1+∑ j : Fin 4,(k j:ℝ)^2 := by linarith only [pos k]
    have form : ((wilsonPrincipal 1 0 k)⁻¹)^2=((1+∑ j,(k j:ℝ)^2)^4)⁻¹ := by
      simp [wilsonPrincipal,←inv_pow,←pow_mul]
    rw [form,←div_eq_mul_inv,le_div_iff₀ (pow_pos p 4)]
    by_cases hz : k=0
    · subst k
      simp only [Pi.zero_apply,Int.cast_zero,zero_pow (by decide : 2≠0),sum_const_zero,add_zero,one_pow,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => abs_nonneg _)))
    obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun i => (k i).natAbs) univ_nonempty
    have h (i) : |(k i:ℝ)|≤|(k j:ℝ)| := by
      have eq (t : ℤ) : (t.natAbs:ℝ)=|(t:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      rw [←eq,←eq]; exact_mod_cast hj i (mem_univ i)
    have one : 1≤|(k j:ℝ)| := by
      by_contra! hn
      apply hz; funext i
      have b := lt_of_le_of_lt (h i) hn
      rw [←Int.cast_abs] at b
      have m : |k i|<(1:ℤ) := by exact_mod_cast b
      exact (abs_lt.mp m |> fun ⟨a,c⟩ => by change k i=0; omega)
    have total : (∑ i : Fin 4,(k i:ℝ)^2)≤4*|(k j:ℝ)|^2 := by
      calc
        _ ≤ ∑ _ : Fin 4,|(k j:ℝ)|^2 := sum_le_sum fun i _ => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
        _ = _ := by simp [nsmul_eq_mul]
    have big : 1+(∑ i,(k i:ℝ)^2)≤5*|(k j:ℝ)|^2 := by nlinarith only [total,one,sq_nonneg (|(k j:ℝ)|-1)]
    have bj := bd j k
    have coeff : |(k j:ℝ)|^8 * ‖mFourierCoeff F k‖≤C j := by
      apply le_trans _ bj
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_mul,abs_of_pos (by positivity : 0<2*π)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])
    have dom : C j≤∑ i : Fin 4,|C i| := (le_abs_self _).trans (single_le_sum (f:=fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ j))
    calc
      _ ≤ ‖mFourierCoeff F k‖*(5*|(k j:ℝ)|^2)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le big 4) (norm_nonneg _)
      _ = 625*(|(k j:ℝ)|^8 * ‖mFourierCoeff F k‖) := by ring
      _ ≤ M := (mul_le_mul_of_nonneg_left (coeff.trans dom) (by norm_num : 0≤(625:ℝ))).trans (le_add_of_nonneg_left (norm_nonneg _))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound ((WilsonCharge.principal_square_summable 1 0).mul_left M)

end UV.WilsonWiener
