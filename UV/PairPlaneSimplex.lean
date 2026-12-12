import UV.ThermalDuhamelSimplex

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open ThermalPair.Duhamel
variable {j : ℕ}

def weight (e : Fin j → ℕ) (u : Fin j → ℝ) := (∏ i, (√(u i))^(e i))⁻¹
def area (e : Fin j → ℕ) := ∫ u in simplex j 1, weight e u

theorem weight_nn (e : Fin j → ℕ) (u : Fin j → ℝ) : 0 ≤ weight e u := by
  unfold weight; positivity

theorem area_nn (e : Fin j → ℕ) : 0 ≤ area e := integral_nonneg (weight_nn e)

theorem weight_int (e : Fin j → ℕ) (he : ∀ i, e i ≤ 1) (ht : 0 < t) :
    IntegrableOn (weight e) (simplex j t) := by
  let f (i : Fin j) := (Ioo 0 t).indicator (fun r : ℝ => ((√r)^(e i))⁻¹)
  have hi (i : Fin j) : Integrable (f i) := by
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (he i) with h|h
    · simp only [h,pow_zero,inv_one]
      exact integrableOn_const measure_Ioo_lt_top.ne
    have hr := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (show (-1:ℝ)< -(1/2:ℝ) by norm_num)
    apply hr.congr_fun _ measurableSet_Ioo
    intro r hr
    simp [h,sqrt_eq_rpow,Real.rpow_neg hr.1.le]
  have hp : Integrable (fun u : Fin j → ℝ => ∏ i, f i (u i)) := Integrable.fintype_prod hi
  apply hp.integrableOn.congr_fun _ (simplex_measurable j t)
  intro u hu
  rw [weight,←Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := Finset.single_le_sum (f:=u) (fun k _ => (hu.1 k).le) (Finset.mem_univ i)
  exact indicator_of_mem (s:=Ioo 0 t) ⟨hu.1 i,hi.trans_lt hu.2⟩ _

theorem scale_simplex (e : Fin j → ℕ) (ht : 0 < t) :
    (∫ u in simplex j t, weight e u) = area e * t^j / (√t)^(∑ i,e i) := by
  have hm (u : Fin j → ℝ) : t • u ∈ simplex j t ↔ u ∈ simplex j 1 := by
    simp only [simplex,mem_setOf_eq,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    simp [mul_pos_iff_of_pos_left ht,show t*(∑ i,u i) < t ↔ (∑ i,u i) < 1 by
      constructor <;> intro hx <;> nlinarith]
  have he (u : Fin j → ℝ) :
      (simplex j t).indicator (weight e) (t • u) =
        ((√t)^(∑ i,e i))⁻¹ * (simplex j 1).indicator (weight e) u := by
    by_cases hu : u ∈ simplex j 1
    · rw [indicator_of_mem ((hm u).mpr hu),indicator_of_mem hu]
      simp only [weight,Pi.smul_apply,smul_eq_mul,Real.sqrt_mul ht.le,mul_pow,
        Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,mul_inv]
    rw [indicator_of_notMem (mt (hm u).mp hu),indicator_of_notMem hu,mul_zero]
  have h := Measure.integral_comp_smul_of_nonneg volume ((simplex j t).indicator (weight e)) t
    (hR:=ht.le)
  simp_rw [he] at h
  rw [integral_const_mul,integral_indicator (simplex_measurable j 1),integral_indicator
    (simplex_measurable j t),Module.finrank_pi,Fintype.card_fin,smul_eq_mul] at h
  unfold area
  field_simp at h ⊢
  linarith

theorem weight_mass (e : Fin j → ℕ) (he : ∀ i, e i ≤ 1) (ht : 0 < t) :
    (∫⁻ u in simplex j t, ENNReal.ofReal (weight e u)) =
      ENNReal.ofReal (area e * t^j / (√t)^(∑ i,e i)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (weight_int e he ht)
    (ae_of_all _ (weight_nn e)),scale_simplex e ht]

end UV.PairPlane
