import UV.ShellHeatArcs
import UV.ContinueShellReturnMarks
noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n j : ℕ} (K : Neumann n) (i : Fin n) {d t : ℝ}

def cost (j : ℕ) (d t : ℝ) :=
  exp (-d*t) / t^3 * traceCost K i j (d*t)

def power (n j : ℕ) := (j:ℝ)-N n-3

theorem power_id (hd : 0 < d) (ht : 0 < t) (j n : ℕ) :
    (d*t)^(-N n)*(d*t)^j/t^3 = d^(-N n)*d^j*t^(power n j) := by
  unfold power
  rw [Real.mul_rpow hd.le ht.le,mul_pow,Real.rpow_sub ht,Real.rpow_sub ht,Real.rpow_natCast,
    Real.rpow_neg ht.le]
  norm_num
  ring

theorem cost_pos (hd : 0 < d) (ht : 0 < t) (j : ℕ) : 0 ≤ cost K i j d t :=
  mul_nonneg (by positivity) (trace_pos K i _ (mul_pos hd ht))

theorem cost_meas (d : ℝ) (j : ℕ) : Measurable (cost K i j d) :=
  (show Measurable (fun t => exp (-d*t)/t^3) by fun_prop).mul
    ((trace_meas K i j).comp (measurable_const.mul measurable_id))

theorem cost_lower (hd : 0 < d) (hj : 0 < j) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ioo 0 d⁻¹, c*t^(power n j) ≤ cost K i j d t := by
  obtain ⟨c,hc,hl⟩ := trace_lower K i hj
  refine ⟨exp (-1)*c*d^(-N n)*d^j,by positivity,?_⟩
  intro t ht
  have ht' := ht.1
  have hh : d*t ≤ 1 := by
    have h := (lt_div_iff₀ hd).mp (by simpa using ht.2 : t < 1/d)
    linarith
  have hs := mul_pos hd ht'
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith : (-1:ℝ) ≤ -d*t))
      (by positivity : 0 ≤ t^3)) (hl _ ⟨hs,hh⟩) (by positivity) (by positivity))
  linear_combination -(exp (-1)*c) * (power_id hd ht' j n)

theorem cost_integrable (hd : 0 < d) (hj : 0 < j) (hp : 2+N n < j) :
    IntegrableOn (cost K i j d) (Ioi 0) := by
  obtain ⟨C,hC,hb⟩ := trace_upper K i hj
  have hi (s : ℝ) (hs : -1 < s) :
      IntegrableOn (fun t => t^s*exp (-d*t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hs (le_refl (1:ℝ)) hd
  have h₁ := (hi (power 0 j) (by unfold power N; norm_num; linarith [N_nonneg n])).const_mul (C*d^j)
  have h₂ := (hi (power n j) (by unfold power; linarith)).const_mul (C*d^(-N n)*d^j)
  refine (h₁.add h₂).mono' (cost_meas K i d j).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [Real.norm_of_nonneg (cost_pos K i hd ht _)]
  apply (mul_le_mul_of_nonneg_left (hb (d*t) (mul_pos hd ht))
    (by positivity : 0 ≤ exp (-d*t)/t^3)).trans_eq
  have h₀ := power_id hd ht j 0
  simp only [N,Nat.cast_zero,zero_div,neg_zero,Real.rpow_zero,one_mul] at h₀
  simp only [Pi.add_apply]
  linear_combination (C*exp (-d*t)) * h₀ + (C*exp (-d*t)) * (power_id hd ht j n)

theorem cost_iff (hd : 0 < d) (hj : 0 < j) :
    IntegrableOn (cost K i j d) (Ioi 0) ↔ 2+(n:ℝ)/2 < j := by
  refine ⟨?_,cost_integrable K i hd hj⟩
  intro hi
  obtain ⟨c,hc,hl⟩ := cost_lower K i hd hj
  have hn : IntegrableOn (fun t : ℝ => t^(power n j)) (Ioo 0 d⁻¹) := by
    refine ((hi.mono_set Ioo_subset_Ioi_self).const_mul c⁻¹).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (rpow_nonneg ht.1.le _)]
    simpa [hc.ne'] using mul_le_mul_of_nonneg_left (hl t ht) (inv_nonneg.mpr hc.le)
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (inv_pos.mpr hd)).mp hn
  unfold power N at this
  linarith

end UV.ShellHeat
