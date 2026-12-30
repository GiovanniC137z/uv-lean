import UV.FermiLengthTransfer

/-! From the subordination of a single transfer to the Fermi logarithm.
The massless mode is obtained by a dominated continuous extension. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology

namespace UV.Length

theorem heat_log_integrable {l : ℝ} (hl : 0 < l) (m : ℝ) :
    IntegrableOn (fun t => density l t * exp (-m^2*t)) (Ioi 0) := by
  refine (gaussian_int hl m).mono' ((measurable_density hl).mul
    (show Measurable (fun t : ℝ => exp (-m^2*t)) by fun_prop).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  obtain ⟨a,b⟩ := density_bound hl ht
  rw [norm_of_nonneg (mul_nonneg a (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right b (exp_pos _).le

private def cycle (l m : ℝ) (n : ℕ) (t : ℝ) :=
  ((-1:ℝ)^n/((n:ℝ)+1)) *
    (prefactor ((n+1:ℝ)*l) t * gaussian ((n+1:ℝ)*l) t * exp (-m^2*t))

theorem heat_log_pos {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    (∫ t in Ioi (0:ℝ), density l t * exp (-m^2*t)) = logTerm (l*m) := by
  have hi (n : ℕ) : IntegrableOn (cycle l m n) (Ioi 0) :=
    (gaussian_int (mul_pos (by positivity : 0 < (n:ℝ)+1) hl) m).const_mul _
  have hn (n : ℕ) : (∫ t in Ioi (0:ℝ), ‖cycle l m n t‖) ≤ exp (-(l*m))^n := by
    calc
      _ = ∫ t in Ioi (0:ℝ), (1/((n:ℝ)+1)) *
          (prefactor ((n+1:ℝ)*l) t * gaussian ((n+1:ℝ)*l) t * exp (-m^2*t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change 0 < t at ht
        have hp : 0 < prefactor ((n+1:ℝ)*l) t := by unfold prefactor; positivity
        simp [cycle,gaussian,Real.norm_eq_abs,
          abs_of_pos hp,abs_of_pos (exp_pos _),abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
      _ ≤ _ := by
        rw [integral_const_mul,transfer (by positivity) hm.le,←exp_nat_mul]
        calc
          _ ≤ 1*exp ((n:ℝ)* -(l*m)) :=
            mul_le_mul (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by simp) |>.trans
              (by norm_num)) (exp_le_exp.mpr (by nlinarith [mul_pos hl hm]))
                (exp_pos _).le zero_le_one
          _ = _ := one_mul _
  have hs : Summable (fun n => ∫ t in Ioi (0:ℝ), ‖cycle l m n t‖) :=
    .of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hn
      (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by exact neg_lt_zero.mpr (mul_pos hl hm))))
  have hsum := hasSum_integral_of_summable_integral_norm hi hs
  let q := exp (-(l*m))
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (show |(-q)|<1 by
    rw [abs_neg,abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hl hm)))).neg
  have H : HasSum (fun n => ∫ t in Ioi (0:ℝ), cycle l m n t) (logTerm (l*m)) := by
    rw [show -(-log (1- -q)) = logTerm (l*m) by simp [q,logTerm]] at h
    apply h.congr_fun
    intro n
    unfold cycle
    rw [integral_const_mul,transfer (by positivity) hm.le]
    have hc : exp (-(((n:ℝ)+1)*l)*m) = q^(n+1) := by
      unfold q
      rw [←exp_nat_mul]
      push_cast
      ring_nf
    simp only [hc,←neg_one_mul q,mul_pow]
    ring
  rw [← hsum.unique H]
  apply integral_congr_ae
  filter_upwards with t
  unfold density
  rw [←tsum_mul_left,←tsum_mul_right]
  refine tsum_congr fun n => ?_
  unfold cycle signed term prefactor
  field_simp

theorem heat_log {l m : ℝ} (hl : 0 < l) (hm : 0 ≤ m) :
    (∫ t in Ioi (0:ℝ), density l t * exp (-m^2*t)) = logTerm (l*m) := by
  rcases hm.eq_or_lt with e|e
  · subst m
    let f := fun (s t : ℝ) => density l t * exp (-s^2*t)
    have h : Tendsto (fun s => ∫ t in Ioi (0:ℝ), f s t) (𝓝[>] 0)
        (𝓝 (∫ t in Ioi (0:ℝ), f 0 t)) := by
      apply tendsto_integral_filter_of_dominated_convergence (f 0)
        (.of_forall fun s => (heat_log_integrable hl s).aestronglyMeasurable) _
        (heat_log_integrable hl 0)
      · exact .of_forall fun t => ((show Continuous (fun s => f s t) by unfold f; fun_prop).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine .of_forall fun s => ?_
      filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have hp := (density_bound hl ht).1
      unfold f
      rw [norm_of_nonneg (mul_nonneg hp (exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by simp [sq_nonneg s]) (le_of_lt ht))) hp
    have cont : Continuous (fun s : ℝ => logTerm (l*s)) := by
      exact (continuous_const.add (continuous_const.mul continuous_id).neg.rexp).log
        (fun _ => ne_of_gt (by dsimp; positivity))
    apply tendsto_nhds_unique h
    refine ((cont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (heat_log_pos hl hs).symm
  exact heat_log_pos hl e

end UV.Length
