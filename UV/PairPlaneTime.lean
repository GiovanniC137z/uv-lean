import UV.PairPlaneRoot
import UV.PairPlaneGreen

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open ThermalPair.Duhamel
variable {j : ℕ}

theorem W_le (d : ℕ) (hL : 0 < L) (ht : 0 < t) :
    0 ≤ W d L t ∧ W d L t ≤ t*mass d L := by
  refine ⟨integral_nonneg (fun p => (exp_pos _).le),?_⟩
  rw [W_laplace d L ht,←b_mass d hL]
  have hi : IntegrableOn (fun v => exp (-t*v)*b d L v) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0).integrable.mono'
      (by fun_prop) (ae_of_all _ fun v => by
        rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (b_range d L v).1]
        exact mul_le_of_le_one_right (exp_pos _).le (b_range d L v).2)
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply integral_mono_ae hi (b_int d hL)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact mul_le_of_le_one_left (b_range d L v).1
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (mem_Ioi.mp hv).le))

theorem W_measurable (d : ℕ) (L : ℝ) : Measurable (W d L) := by
  have h : Measurable (fun p : ℝ × (Y d × Y d) => heat L p.1 p.2) := by
    unfold heat sep; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

def cost (d N : ℕ) (L m t : ℝ) := W d L t/(2*t) * exp (-(m^2)*t) * (t^N/t^2)

theorem cost_int (d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hL : 0 < L) {m : ℝ} (hm : 0 < m) :
    Integrable (cost d N L m) dt := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (b:=m^2) (p:=1) (s:=(N-2:ℕ)) (by linarith [Nat.cast_nonneg (α:=ℝ) (N-2)]) le_rfl (by positivity)
  simp only [Real.rpow_natCast,Real.rpow_one] at hi
  have hw := W_measurable d L
  apply (hi.integrable.const_mul (mass d L/2)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold cost; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  obtain ⟨hn,hb⟩ := W_le d hL ht'
  unfold cost
  rw [Real.norm_of_nonneg (by positivity)]
  have he : t^N/t^2 = t^(N-2) := (pow_sub₀ _ ht'.ne' hN).symm
  rw [he]
  apply le_trans (b:=mass d L/2 * exp (-(m^2)*t) * t^(N-2))
  · have h : W d L t/(2*t) ≤ mass d L/2 := by field_simp; linarith
    gcongr
  exact le_of_eq (by ring)

theorem root_time (d : ℕ) (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    (e : Fin j → ℕ) (he : ∀ i, e i ≤ 1) (n : Fin (j+1) → ℕ)
    {c : ℕ} (hn : ∑ i,n i = (∑ i,e i) + 2*c) (hN : 2 ≤ j+c)
    (a : Pol j) (q : Marks n) {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (p : Θ → Fin (j+1) → Momentum) :
    (∫⁻ t, ENNReal.ofReal (W d L t/(2*t) * exp (-(m^2)*t)) *
      (∫⁻ θ, ∫⁻ u in simplex j t, ∫⁻ k, ENNReal.ofReal
        (term e n a q (p θ) t u k) ∂volume ∂volume ∂μ) ∂dt) < ⊤ := by
  let B := (2*π)^2 * area e * factors n q
  have hb : 0 ≤ B := mul_nonneg (mul_nonneg (sq_nonneg _) (area_nn _)) (factors_nn _ _)
  have h := (cost_int d hN hL hm).const_mul B
  refine lt_of_le_of_lt ?_ (show (∫⁻ t, ‖B*cost d (j+c) L m t‖ₑ ∂dt) < ⊤ from h.2)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hw := (W_le d hL ht').1
  have hi := lintegral_mono (μ:=μ) fun θ => simplex_bound e he n hn a q (p θ) ht'
  rw [lintegral_const,measure_univ,mul_one] at hi
  apply (mul_le_mul_of_nonneg_left hi (zero_le _)).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [Real.enorm_of_nonneg (by unfold cost; positivity)]
  apply le_of_eq
  congr 1
  unfold cost B
  ring

end UV.PairPlane
