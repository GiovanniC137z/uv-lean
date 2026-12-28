import UV.ZeroCollarUniform

/-! First choose the angular tail and then take the small-time limit at fixed truncation. All estimates are uniform for the fractional shift. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

theorem loss_error_limit (F G : ℝ → ℝ → ℝ)
    (h : ∀ s,0<s → s≤1 → Control (F s) ∧ Control (G s) ∧
      (∀ b,Summable (sample (F s) b)) ∧ (∀ b,Summable (sample (G s) b)) ∧
      (∀ x,0≤x → |F s x-G s x|≤9*s)) (a : ℝ) :
    Tendsto (fun s => loss (F s) a-loss (G s) a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt ((1080/ε)^2)
  have hn' : 0<(n:ℝ) := (sq_nonneg _).trans_lt hn
  have hN : 1≤n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (by exact_mod_cast hn'))
  have hl : 1080/√(n:ℝ)<ε := by
    have hg : 1080/ε<√(n:ℝ) := (lt_sqrt (by positivity) hn'.le).mpr hn
    exact (div_lt_iff₀ (by positivity)).mpr
      ((div_lt_iff₀ hε).mp hg |>.trans_eq (mul_comm ..))
  have ht : Tendsto (fun s : ℝ => 1080/√(n:ℝ)+(18+36*n)*s) (𝓝[>] 0)
      (𝓝 (1080/√(n:ℝ))) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x:=1080/√(n:ℝ))).add
        ((show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (18+36*(n:ℝ)))
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    ht.eventually (gt_mem_nhds hl)] with s hs hu he
  obtain ⟨hf,hg,hf',hg',hm⟩ := h s hs hu.2.le
  rw [Real.dist_eq,sub_zero]
  exact (all_difference hf hg hf' hg' (show 0<s from hs).le hm a hN).trans_lt he

end UV.QuarticTrace