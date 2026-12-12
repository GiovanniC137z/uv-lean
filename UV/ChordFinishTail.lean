import UV.ChordFinishDisplays

/-! Input-frequency tails and concentration of the common free law. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace UV.HeatLinkDeterminant

theorem gradient_tail {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (k : I → OSFourSpace)
    {m L Y : ℝ} (hm : 0<m) (hl : 0<L)
    (hy : Summable (fun i => ‖k i‖^2*‖T (b i)‖^2))
    (hu : (∑' i, ‖k i‖^2*‖T (b i)‖^2) ≤ Y^2) :
    (∑' i, if L < ‖k i‖ then (inner ℂ (b i) (T.adjoint (T (b i)))).re/m^2 else 0)
      ≤ (m^2)⁻¹*(L^2)⁻¹*Y^2 := by
  let c := (m^2)⁻¹*(L^2)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  let f := fun i => if L < ‖k i‖ then (inner ℂ (b i) (T.adjoint (T (b i)))).re/m^2 else 0
  have eq i : (inner ℂ (b i) (T.adjoint (T (b i)))).re = ‖T (b i)‖^2 := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have pos i : 0≤f i := by unfold f; rw [eq]; split <;> positivity
  have bound i : f i ≤ c * (‖k i‖^2*‖T (b i)‖^2) := by
    unfold f
    rw [eq]
    split
    · rename_i h
      calc
        _ = c*(L^2*‖T (b i)‖^2) := by dsimp [c]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hl.le h.le 2) (sq_nonneg _)) hc
    · positivity
  apply (((hy.mul_left c).of_nonneg_of_le pos bound).tsum_le_tsum bound (hy.mul_left c)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hu hc

/-- The eventual lower bound expresses the liminf even if the latter
is positive infinity, a case where real-valued liminf need not agree. -/
theorem common_lower {ι : Type*} {l : Filter ι} (b : ι → NormalReciprocalBasis) (V : ι → ℝ)
    (hv : Tendsto V l atTop) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {m α η F : ℝ} (hm : 0<m) (ha : 0<α) (he : 0<η)
    (hμ : 0 < μ.real (Icc (η/2) η))
    (hi : ∀ i, Integrable (fun r => exp (powerLog (b i) m α r)) μ)
    (lim : Tendsto (fun i => powerLog (b i) m α η / V i) l (𝓝 F)) :
    ∀ c<F, ∀ᶠ i in l,
      c < log (∫ r, exp (powerLog (b i) m α r) ∂μ) / V i := by
  intro c hc
  let M := μ.real (Icc (η/2) η)
  have ln := ((tendsto_const_nhds (x:=log M)).div_atTop hv).add lim
  rw [zero_add] at ln
  filter_upwards [ln.eventually_const_lt hc,hv.eventually_gt_atTop 0] with i hlo hv'
  have cap : M * exp (powerLog (b i) m α η) ≤ ∫ r, exp (powerLog (b i) m α r) ∂μ := by
    let f := fun r => exp (powerLog (b i) m α r)
    calc
      _ = ∫ _ in Icc (η/2) η, f η ∂μ := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ r in Icc (η/2) η, f r ∂μ := by
        apply setIntegral_mono_on (integrable_const _).integrableOn (hi i).integrableOn measurableSet_Icc
        intro r hr
        have hp := lt_of_lt_of_le (half_pos he) hr.1
        apply exp_le_exp.mpr
        unfold powerLog
        rw [radialVacuumLog_eq (b i) hm zero_lt_one (rpow_pos_of_pos hp α),
            radialVacuumLog_eq (b i) hm zero_lt_one (rpow_pos_of_pos he α),one_mul,one_mul]
        exact freeLog_antitone (b i) hm (sqrt_pos.mpr (rpow_pos_of_pos hp α))
          (sqrt_le_sqrt (rpow_le_rpow hp.le hr.2 ha.le))
      _ ≤ _ := setIntegral_le_integral (hi i) (Eventually.of_forall fun _ => (exp_pos _).le)
  have h := log_le_log (mul_pos hμ (exp_pos _)) cap
  rw [log_mul hμ.ne' (exp_pos _).ne',log_exp] at h
  rw [←add_div] at hlo
  exact hlo.trans_le (div_le_div_of_nonneg_right h hv'.le)

end UV.HeatLinkDeterminant
