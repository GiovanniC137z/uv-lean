import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import UV.ShellHeatPower

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

variable {j : ℕ} (i : Fin n) {d : ℝ}

theorem cost_short_upper (hd : 0 < d) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo 0 d⁻¹, cost K i j d t ≤ C*t^(power n j) := by
  obtain ⟨C,hC,hb⟩ := trace_upper K i hj
  refine ⟨2*C*d^(-N n)*d^j,by positivity,?_⟩
  intro t ht
  have ht' := ht.1
  have hs := mul_pos hd ht'
  have hh : d*t ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ht.2.le hd.le).trans_eq (inv_mul_cancel₀ hd.ne')
  have hg : 1 ≤ (d*t)^(-N n) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hh (neg_nonpos.mpr (N_nonneg n))
  apply (mul_le_mul (div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.mpr (by nlinarith : -d*t ≤ 0)) (by positivity : 0 ≤ t^3))
    (hb _ hs) (trace_pos K i _ hs) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1+(d*t)^(-N n) ≤ 2*(d*t)^(-N n) by linarith) hC.le)
    (pow_nonneg hs.le j)) (by positivity : 0 ≤ 1/t^3)).trans_eq
  linear_combination 2*C*(power_id hd ht' j n)

theorem critical_log (hd : 0 < d) (hj : (j:ℝ) = 2+(n:ℝ)/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε ∈ Ioo 0 d⁻¹,
      IntegrableOn (cost K i j d) (Ioo ε d⁻¹) ∧
      (∫ t in Ioo ε d⁻¹, cost K i j d t) ∈ Icc (c*log (d⁻¹/ε)) (C*log (d⁻¹/ε)) := by
  have hpos : 0 < j := by
    have : (0:ℝ) < j := by rw [hj]; positivity
    exact_mod_cast this
  obtain ⟨c,hc,hlo⟩ := cost_lower K i hd hpos
  obtain ⟨C,hC,hhi⟩ := cost_short_upper K i hd hpos
  have hp : power n j = -1 := by unfold power N; rw [hj]; ring
  simp only [hp,Real.rpow_neg_one] at hlo hhi
  refine ⟨c,C,hc,hC,?_⟩
  intro ε hε
  have he := hε.1
  have hsub := Ioo_subset_Ioo_left (b:=d⁻¹) he.le
  have hi (a : ℝ) : IntegrableOn (fun t : ℝ => a*t⁻¹) (Ioo ε d⁻¹) := by
    have hc' : ContinuousOn (fun t : ℝ => a*t⁻¹) (Icc ε d⁻¹) :=
      continuousOn_const.mul (continuousOn_id.inv₀ fun _ h => (he.trans_le h.1).ne')
    exact hc'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcost : IntegrableOn (cost K i j d) (Ioo ε d⁻¹) := by
    refine (hi C).mono' (cost_meas K i d j).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (cost_pos K i hd (hsub ht).1 _)]
    exact hhi t (hsub ht)
  have heq (a : ℝ) : (∫ t in Ioo ε d⁻¹, a*t⁻¹) = a*log (d⁻¹/ε) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hε.2.le,
      intervalIntegral.integral_const_mul,integral_inv_of_pos he (inv_pos.mpr hd)]
  rw [← heq c,← heq C]
  exact ⟨hcost,setIntegral_mono_on (hi c) hcost measurableSet_Ioo (fun t ht => hlo t (hsub ht)),
    setIntegral_mono_on hcost (hi C) measurableSet_Ioo (fun t ht => hhi t (hsub ht))⟩

end UV.ShellHeat
