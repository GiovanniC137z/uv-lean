import UV.RootMixedCoframe

/-! The mixed Fourier transform in an arbitrary finite number of
normal directions with the Lebesgue factor (2π)⁻ⁿ. -/
noncomputable section
open Real MeasureTheory
namespace UV.RootVisits

variable {ι : Type*} [Fintype ι]

private theorem norm_factor {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (√(4*π*t)^n)⁻¹ = (4*π*t)^(-(n:ℝ)/2) := by
  rw [sqrt_eq_rpow,←rpow_mul_natCast (by positivity),←rpow_neg (by positivity)]
  congr 1
  ring

theorem mixed_heat_kernel {t : ℝ} (ht : 0 < t) (k : ℝ) (v z : ι → ℝ) :
    (∫ ξ : ι → ℝ, symbolWave v z t k ξ) / (2*(π:ℂ))^(Fintype.card ι) =
    (((4*π*t)^(-(Fintype.card ι:ℝ)/2) * exp (-(∑ i, z i^2)/(4*t)):ℝ):ℂ) * phase v z k := by
  let f (i : ι) (x : ℝ) := Complex.exp (-(t:ℂ)*((x:ℂ)+↑(v i*k))^2+Complex.I*(x:ℂ)*z i)
  have a : (∫ ξ, symbolWave v z t k ξ) = ∏ i, ∫ x, f i x := by
    simp_rw [split_wave]
    exact integral_fintype_prod_volume_eq_prod f
  have e := Finset.prod_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun i _ => shifted_heat_kernel ht (v i*k) (z i))
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,Finset.prod_const,Finset.prod_mul_distrib,phase_prod,
    ←Complex.ofReal_prod,←Real.exp_sum,←Finset.sum_div,Finset.sum_neg_distrib] at e
  simp only [Finset.prod_const,Finset.card_univ] at e
  unfold f at a
  rw [a,e,←norm_factor ht,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]
  ring

theorem mixed_integrable {t : ℝ} (ht : 0 < t) (k : ℝ) (v z : ι → ℝ) :
    Integrable (symbolWave v z t k) := by
  by_contra hx
  have e := mixed_heat_kernel ht k v z
  rw [integral_undef hx,zero_div] at e
  have hp : 0 < (4*π*t)^(-(Fintype.card ι:ℝ)/2)*exp (-(∑ i, z i^2)/(4*t)) := by positivity
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (Complex.exp_ne_zero _)) e.symm

end UV.RootVisits
