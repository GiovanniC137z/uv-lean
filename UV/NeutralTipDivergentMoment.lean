import UV.NeutralTipChargeTaylor

/-! The first infinite moment controls the tenth electric coefficient
without needing an exact asymptotic constant for the tail. -/
noncomputable section
namespace UV.NeutralTipCharge
open MeasureTheory Real Filter Set
open scoped Topology ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
variable {A : Ω→ℝ} (mA : Measurable A) (pos : ∀ ω,0≤A ω)
include mA pos

private theorem finite_truncated_moment (n : ℕ) (C : ℝ) :
    Integrable ({ω | A ω≤C}.indicator (fun ω => A ω^n)) μ := by
  let S := {ω | A ω≤C}
  have ms : MeasurableSet S := measurableSet_le mA measurable_const
  apply Integrable.of_bound (C:=(max C 0)^n) ((mA.pow_const n).indicator ms).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  by_cases hs : ω∈S
  · rw [indicator_of_mem hs,Real.norm_of_nonneg (pow_nonneg (pos _) _)]
    exact pow_le_pow_left₀ (pos _) ((show A ω≤C from hs).trans (le_max_left ..)) _
  · rw [indicator_of_notMem hs,norm_zero]
    positivity

private theorem arbitrarily_large_tenth_moment (inf : ¬ Integrable (fun ω => A ω^10) μ) (b : ℝ) :
    ∃ N : ℕ,b < ∫ ω in {ω | A ω≤(N:ℝ)},A ω^10 ∂μ := by
  let S (N : ℕ) := {ω | A ω≤(N:ℝ)}
  have ms (N) : MeasurableSet (S N) := measurableSet_le mA measurable_const
  let F (N : ℕ) (ω : Ω) := ENNReal.ofReal (S N |>.indicator (fun ω => A ω^10) ω)
  have nn N ω : 0≤(S N).indicator (fun ω => A ω^10) ω := indicator_nonneg (fun ω _ => pow_nonneg (pos ω) _) _
  have monotone : Monotone F := by
    intro i j hij ω
    apply ENNReal.ofReal_le_ofReal
    apply indicator_le_indicator_of_subset
    · exact fun _ h => (show A _≤(i:ℝ) from h).trans (by exact_mod_cast hij)
    · exact fun ω => pow_nonneg (pos ω) _
  have eqn (ω) : (⨆ N,F N ω)=ENNReal.ofReal (A ω^10) := by
    obtain ⟨N,hN⟩ := exists_nat_ge (A ω)
    exact le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (indicator_le_self' (fun _ _ => pow_nonneg (pos _) _) _))
      (by have eq : F N ω=ENNReal.ofReal (A ω^10) := by simp only [F,indicator_of_mem (show ω∈S N from hN)]
          exact eq ▸ le_iSup (fun n => F n ω) N)
  have top : ∫⁻ ω,ENNReal.ofReal (A ω^10) ∂μ = ⊤ := by
    by_contra ne
    exact inf ⟨(mA.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun ω => pow_nonneg (pos _) _)).2 (lt_top_iff_ne_top.mpr ne)⟩
  rw [←lintegral_congr (μ:=μ) eqn,lintegral_iSup (fun n => ((mA.pow_const 10).indicator (ms n)).ennreal_ofReal) monotone] at top
  obtain ⟨N,hN⟩ := lt_iSup_iff.mp (show ENNReal.ofReal b < (⨆ n,∫⁻ ω,F n ω ∂μ) from top ▸ ENNReal.ofReal_lt_top)
  refine ⟨N,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal (finite_truncated_moment μ mA pos 10 N) (.of_forall (nn N)),
    integral_indicator (ms _)] at hN
  by_contra! hb
  exact (not_le_of_gt hN) (ENNReal.ofReal_le_ofReal hb)

omit [IsFiniteMeasure μ] mA pos in
private theorem taylor_small_lower {x : ℝ} (hx : 0≤x) (hb : x≤1) :
    x^10/(2*(Nat.factorial 10:ℝ)) ≤ exp (-x)-laplacePoly 9 x := by
  have q := (UV.exp_neg_signed_taylor_remainder hx 10).2
  have nine : laplacePoly 10 x=laplacePoly 9 x+x^10/(Nat.factorial 10:ℝ) := by
    change (∑ k ∈ Finset.range 11, (-x)^k/(k.factorial:ℝ))=_
    rw [Finset.sum_range_succ]
    rw [show (-x)^10=x^10 by ring]
    rfl
  change (-1:ℝ)^11*(exp (-x)-laplacePoly 10 x)≤x^11/(Nat.factorial 11:ℝ) at q
  rw [nine] at q
  norm_num [Nat.factorial] at q ⊢
  have s : x^11≤x^10 := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hx _) hb
  linarith only [q,s,pow_nonneg hx 10]

/-- If the ninth moment is finite and the tenth infinite, the integral
after subtraction of its actual even electric jet through degree eighteen
has a divergent twentieth-order quotient. The proof uses only positive
pointwise Taylor remainders and recovers the full tenth moment by caps. -/
theorem divergent_twentieth_of_moments (mom : ∀ n : ℕ,n≤9 → Integrable (fun ω => A ω^n) μ)
    (inf : ¬ Integrable (fun ω => A ω^10) μ) :
    Tendsto (fun e : ℝ => ((∫ ω, exp (-(e^2*A ω)) ∂μ) - chargeMomentPolynomial μ A (e^2))/e^20)
      (𝓝[>] 0) atTop := by
  let c : ℝ := 2*(Nat.factorial 10:ℝ)
  have hc : 0<c := by dsimp [c]; positivity
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN⟩ := arbitrarily_large_tenth_moment μ mA pos inf (c*b)
  have n0 : 0<(N:ℝ)+1 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sqrt_pos.mpr (inv_pos.mpr n0))).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with e he he'
  have epos : 0<e := he
  have hsmall : e^2≤((N:ℝ)+1)⁻¹ := (pow_le_pow_left₀ epos.le he'.le 2).trans_eq (sq_sqrt (inv_nonneg.mpr n0.le))
  let u := e^2
  have hu : 0<u := sq_pos_of_pos epos
  let G := fun ω => exp (-(u*A ω))-laplacePoly 9 (u*A ω)
  have hi : Integrable (fun ω => exp (-(u*A ω))) μ := by
    apply Integrable.of_bound (C:=1) (by fun_prop)
    exact ae_of_all _ fun ω => (Real.norm_of_nonneg (exp_pos _).le).trans_le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le (pos ω))))
  have ep (ω) : laplacePoly 9 (u*A ω) =
      ∑ k ∈ Finset.range 10, ((-u)^k/(k.factorial:ℝ))*A ω^k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [←neg_mul,mul_pow]
    ring
  have hp (k : ℕ) (hk : k∈Finset.range 10) := (mom k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).const_mul
    ((-u)^k/(k.factorial:ℝ))
  have gi : Integrable G μ := hi.sub (by simp_rw [ep]; exact integrable_finset_sum _ hp)
  have gv : (∫ ω,G ω ∂μ) = (∫ ω,exp (-(u*A ω)) ∂μ)-chargeMomentPolynomial μ A u := by
    dsimp [G]
    simp_rw [ep,integral_sub hi (integrable_finset_sum _ hp),integral_finset_sum _ hp,integral_const_mul]
    rfl
  let S := {ω | A ω≤(N:ℝ)}
  have ms : MeasurableSet S := measurableSet_le mA measurable_const
  have pt (ω) : (u^10/c)*S.indicator (fun ω => A ω^10) ω≤G ω := by
    by_cases h : ω∈S
    · rw [indicator_of_mem h]
      have cap : u*A ω≤1 := by
        calc
          _ ≤ ((N:ℝ)+1)⁻¹*(N+1) :=
            mul_le_mul hsmall ((show A ω≤(N:ℝ) from h).trans (by linarith)) (pos _) (inv_nonneg.mpr n0.le)
          _ = _ := inv_mul_cancel₀ n0.ne'
      have est := taylor_small_lower (mul_nonneg hu.le (pos ω)) cap
      dsimp only [c,G]
      rw [mul_pow] at est
      exact (by ring : _ = _).trans_le est
    · rw [indicator_of_notMem h,mul_zero]
      simpa only [laplacePoly,G,show (9:ℕ)+1=10 by decide,show (-1:ℝ)^10=1 by norm_num,one_mul] using
        (UV.exp_neg_signed_taylor_remainder (mul_nonneg hu.le (pos ω)) 9).1
  have inte := integral_mono ((finite_truncated_moment μ mA pos 10 N).const_mul (u^10/c)) gi pt
  rw [integral_const_mul,integral_indicator ms,gv] at inte
  change b ≤ _ / e^20
  rw [show e^20=u^10 by dsimp [u]; rw [←pow_mul]]
  apply (le_div_iff₀ (pow_pos hu _)).mpr
  exact (calc
    b*u^10 ≤ (u^10/c)*(c*b) := by field_simp; exact le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hN.le (by positivity)).trans inte

end UV.NeutralTipCharge
