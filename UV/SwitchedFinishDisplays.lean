import UV.SwitchedFinishResult

/-! Companion estimates for the unnumbered seam and optical displays. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff


/-- The Gaussian straight-segment average has a uniform algebraic floor. -/
theorem averaged_segment_floor {q:ℝ} (hq:0≤q) :
    (exp (-1)/2)/(1+q) ≤ 2*∫ v in (0:ℝ)..1,(1-v)*exp (-(q^2*v^2)) := by
  let a := 1/(2*(1+q))
  let f (v:ℝ) := (1-v)*exp (-(q^2*v^2))
  have pa : 0<a := by unfold a;positivity
  have ha : a≤1/2 := by unfold a;gcongr;linarith
  have c : Continuous f := by unfold f;fun_prop
  have i : IntegrableOn f (Icc 0 1) := c.continuousOn.integrableOn_Icc
  have sub : Icc 0 a ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right (by linarith)
  have nn : 0≤ᶠ[ae (volume.restrict (Icc 0 1))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact mul_nonneg (sub_nonneg.mpr hv.2) (exp_nonneg _)
  have b : (∫ _v in Icc 0 a,(1/2:ℝ)*exp (-1)) ≤ ∫ v in Icc 0 1,f v := by
    apply le_trans _ (setIntegral_mono_set i nn (.of_forall sub))
    apply setIntegral_mono_on (integrable_const _) (i.mono_set sub) measurableSet_Icc
    intro v hv
    have v₀ := hv.1
    have v₁ := hv.2
    have h : q*v≤1 := by
      unfold a at v₁
      rw [le_div_iff₀ (by positivity)] at v₁
      nlinarith
    exact mul_le_mul (show 1/2≤1-v by linarith) (exp_le_exp.mpr
      (by nlinarith only [pow_le_one₀ (mul_nonneg hq v₀) h (n:=2)]))
      (exp_nonneg _) (by linarith)
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left pa.le,smul_eq_mul,
    integral_Icc_eq_integral_Ioc] at b
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (show exp (-1)/2/(1+q)=2*(a*(1/2*exp (-1))) by unfold a; field_simp).trans_le
    (mul_le_mul_of_nonneg_left b zero_le_two)

/-- Power threshold for a tip with extra endpoint or time-window powers. -/
theorem tip_power_criterion {R:ℝ} (hR:0<R) (w n:ℕ) :
    IntegrableOn (fun r:ℝ=>r^((w:ℝ)-(n:ℝ)/2)) (Ioo (0:ℝ) R) ↔ n<2*w+2 := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h
  · exact_mod_cast (show (n:ℝ)<2*w+2 by linarith)
  · have g : (n:ℝ)<2*w+2 := by exact_mod_cast h
    linarith

theorem tip_power_log {ε R:ℝ} (he:0<ε) (hr:ε≤R) (w:ℕ) :
    (∫ r in ε..R,r^((w:ℝ)-((2*w+2:ℕ):ℝ)/2))= log (R/ε) := by
  have eq : (w:ℝ)-((2*w+2:ℕ):ℝ)/2=(-1:ℝ) := by push_cast;ring
  simp only [eq,Real.rpow_neg_one]
  exact integral_inv_of_pos he (he.trans_le hr)

/-- Triangle and reverse triangle with one distinguished large current. -/
theorem separated_current_max {ι E:Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (J:ι→E) (i:ι)
    {ε x:ℝ} (he:0≤ε) (hx:0≤x)
    (small:∀ j,j≠i→‖J j‖^2/2≤ε*x) :
    |sqrt (‖∑ j,J j‖^2/2)-sqrt (‖J i‖^2/2)| ≤
      ((Fintype.card ι:ℝ)-1)*sqrt (ε*x) := by
  haveI : Nonempty ι := ⟨i⟩
  let s := Finset.univ.erase i
  have hc : (s.card:ℝ)=(Fintype.card ι:ℝ)-1 := by
    rw [show s.card=Fintype.card ι-1 by simp [s]]
    rw [Nat.cast_sub (Fintype.card_pos (α:=ι)),Nat.cast_one]
  have h := abs_norm_sub_norm_le (∑ j,J j) (J i)
  rw [←Finset.sum_erase_eq_sub (Finset.mem_univ i)] at h
  have b (j) (hj:j∈s) : ‖J j‖≤sqrt (ε*x)*sqrt 2 := by
    rw [←sqrt_mul (by positivity)]
    exact le_sqrt_of_sq_le (by linarith [small j (Finset.mem_erase.mp hj).1])
  have bound := h.trans ((norm_sum_le s J).trans (Finset.sum_le_sum b))
  rw [Finset.sum_const,nsmul_eq_mul,hc] at bound
  rw [sqrt_div (by positivity),sqrt_div (by positivity),
    sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _),←sub_div,
    abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (by positivity),mul_assoc]
  exact bound

/-- Two equivalent forms of the second resolvent identity yield the
two-sided, twice-smoothed remainder, without commuting any operators. -/
theorem twice_resolvent {A:Type*} [Ring A] (D R K G:A)
    (ld:R*D=1) (rd:D*R=1) (lg:G*(D+K)=1) (rg:(D+K)*G=1) :
    G = R - R*K*R + R*K*G*K*R := by
  have l : G+R*K*G=R := by
    simpa only [mul_add,add_mul,←mul_assoc,ld,one_mul,mul_one] using
      (show R*((D+K)*G)=R by rw [rg,mul_one])
  have r : G+G*K*R=R := by
    simpa only [mul_add,add_mul,mul_assoc,rd,mul_one,one_mul] using
      (show G*(D+K)*R=R by rw [lg,one_mul])
  rw [show R*K*G*K*R=R*K*(G*K*R) by simp only [mul_assoc],
    show G*K*R=R-G from eq_sub_of_add_eq ((add_comm _ _).trans r), mul_sub]
  exact (eq_sub_of_add_eq l).trans (by abel)

/-- Uniform optical sewing estimate under square-root control of both
measured depths. -/
theorem optical_pair_sewing {r u a b c K:ℝ} (hr:0≤r) (hc:0<c)
    (ra:c*sqrt r≤a) (ub:c*sqrt u≤b) (rk:sqrt r≤K) (uk:sqrt u≤K) :
    sqrt (r*u)*(1+((a+b)^2)⁻¹) ≤ K^2+(4*c^2)⁻¹ := by
  have cap : sqrt r*sqrt u ≤ K^2 := by
    rw [sq]
    exact mul_le_mul rk uk (sqrt_nonneg _) ((sqrt_nonneg _).trans rk)
  have gap : 4*c^2*(sqrt r*sqrt u) ≤ (a+b)^2 := by
    have k := pow_le_pow_left₀ (by positivity : 0≤c*sqrt r+c*sqrt u) (add_le_add ra ub) 2
    nlinarith only [k,sq_nonneg (c*sqrt r-c*sqrt u)]
  rw [sqrt_mul hr,mul_add,mul_one]
  apply add_le_add cap
  by_cases h:a+b=0
  · simp only [h,zero_pow (by decide : (2:ℕ)≠0),inv_zero,mul_zero]
    positivity
  rw [←div_eq_mul_inv,div_le_iff₀ (sq_pos_of_ne_zero h),←div_eq_inv_mul,le_div_iff₀ (by positivity)]
  simpa only [mul_comm] using gap

/-- Localization of a near minimizer, directly from the partition of
mass, the two localized lower bounds and the localization error. -/
theorem volume_localization {E V C x y X Y:ℝ} (mass:x+y=1)
    (lower:X≥E*x) (outside:Y≥-C*V*y) (error:X+Y≤E+1+C) :
    (-C*V-E)*y≤1+C := by
  nlinarith only [lower,outside,error,congrArg (E*·) mass]

end UV.ClosedReturn
