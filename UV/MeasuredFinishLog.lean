import UV.MeasuredFinishCut

/-! Both versions of the logarithmic cost, and comparison between
the signed and open densities for a product of ball transforms. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real HarmonicExit DiracTransfer
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a S η U : ℝ}

theorem delay_cost (ha : 0<a) (hs : 0<S) (h : ∀ᵐ t ∂μ, S/4-a≤t)
    (hi : Integrable (fun t => log (1+t/a)) μ) :
    log (S/(4*a)) ≤ ∫ t,log (1+t/a) ∂μ := by
  have e : log (S/(4*a))=∫ _ : ℝ,log (S/(4*a)) ∂μ := by simp
  rw [e]
  apply integral_mono_ae (integrable_const _) hi
  filter_upwards [h] with t ht
  apply Real.log_le_log (by positivity)
  field_simp; linarith

def lossRatio (a U t : ℝ) :=
  (1+2*(a+t)/(4*(a+U)))/(1+2*a/(4*(a+U)))*√(1-t/U)

theorem approximate_delay (ha : 0<a) (hu : 0<U) (hη : η∈Ioo (0:ℝ) 1)
    (h : ∀ᵐ t ∂μ, 0≤t) (hi : Integrable (fun t => log (1+t/a)) μ) :
    max (1-(∫ t,lossRatio a U t ∂μ)/√(1-η)) 0 * log (1+η*U/a) ≤
      ∫ t,log (1+t/a) ∂μ := by
  have he := hη.1
  have he' := hη.2
  let K := √(1-η)
  let L := log (1+η*U/a)
  have hk : 0<K := sqrt_pos.mpr (by linarith)
  have hl : 0≤L := log_nonneg (le_add_of_nonneg_right (by positivity))
  have ir : Integrable (lossRatio a U) μ := by
    apply (integrable_const (2:ℝ)).mono' (show Continuous (lossRatio a U) by
      unfold lossRatio; fun_prop (disch:= intros; positivity)).aestronglyMeasurable
    filter_upwards [h] with t ht
    rw [lossRatio,norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases low : t≤U
    · apply le_trans (mul_le_of_le_one_right (by positivity)
        (sqrt_le_one.mpr (sub_le_self _ (div_nonneg ht hu.le))))
      field_simp; linarith
    · rw [sqrt_eq_zero_of_nonpos (by rw [sub_nonpos,le_div_iff₀ hu]; linarith)]
      norm_num
  have b : (∫ _ : ℝ,L ∂μ) ≤ ∫ t, log (1+t/a)+(L/K)*lossRatio a U t ∂μ := by
    apply integral_mono_ae (integrable_const _) (hi.add (ir.const_mul _))
    filter_upwards [h] with t ht
    by_cases low : t≤η*U
    · have le : K≤lossRatio a U t := by
        apply le_trans (b:=√(1-t/U))
        · exact sqrt_le_sqrt (sub_le_sub_left ((div_le_iff₀ hu).mpr low) 1)
        · apply le_mul_of_one_le_left (sqrt_nonneg _)
          rw [one_le_div (by positivity)]; gcongr; linarith
      have lp : 0≤log (1+t/a) := log_nonneg (le_add_of_nonneg_right (by positivity))
      have lk : L/K*K=L := div_mul_cancel₀ _ hk.ne'
      simp only [Pi.add_apply]
      linarith [mul_le_mul_of_nonneg_left le (div_nonneg hl hk.le)]
    · exact le_add_of_le_of_nonneg (log_le_log (by positivity) (by gcongr; linarith))
        (by unfold lossRatio; positivity)
  rw [integral_const,measureReal_univ_eq_one,one_smul,integral_add hi (ir.const_mul _),integral_const_mul] at b
  change max (1-_/K) 0 * L ≤ _
  rw [max_mul_of_nonneg _ _ hl,zero_mul]
  refine max_le ?_ (integral_nonneg_of_ae (h.mono fun _ ht =>
    log_nonneg (le_add_of_nonneg_right (by positivity))))
  simp only [div_eq_mul_inv] at b ⊢
  linarith

theorem rho_comparison {m v : ℝ} (hs : 0<S) (hv : 0≤v) (hu : 4*(m^2+v)≤S) :
    unitRho m S v ≤ unitRho m S 0 := by
  let x := m^2/S
  let y := (m^2+v)/S
  have xx : 0≤x := by unfold x; positivity
  have xy : x≤y := by unfold x y; gcongr; linarith
  have yy := xx.trans xy
  have h : 0≤1-4*y := by dsimp [y]; field_simp; linarith
  have h' : 0≤1-4*x := by linarith
  have le : (1+2*y)*√(1-4*y) ≤ (1+2*x)*√(1-4*x) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt h,sq_sqrt h']
    nlinarith only [pow_le_pow_left₀ xx xy 2,pow_le_pow_left₀ xx xy 3]
  simp only [unitRho,add_zero, mul_div_assoc]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right le (by positivity)

theorem closed_bounds {m : ℝ} (hm : 0<m) (hs : 4*m^2<S) (arg : ℝ→ℝ) (ma : Measurable arg) (h : ℝ) :
    let u := S/4-m^2
    let D := ∫ v in Ioc (m^2) u, unitRho m S v*ballMark (arg v)^2*exitDensity (m^2) v
    weight (m^2) u * (h^2*unitRho m S 0) ≤ h^2*(unitRho m S 0-D) ∧
      h^2*(unitRho m S 0-D) ≤ h^2*unitRho m S 0 := by
  intro u D
  have hp : 0<S := by linarith [sq_nonneg m]
  have ha : 0<m^2 := sq_pos_of_pos hm
  have nonneg : 0≤D := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro v hv
    have := ha.trans hv.1
    unfold unitRho exitDensity; positivity
  refine ⟨?_,mul_le_mul_of_nonneg_left (sub_le_self _ nonneg) (sq_nonneg _)⟩
  by_cases low : u≤m^2
  · simp [D,weight,low]
  have hu := le_of_not_ge low
  have ie : IntegrableOn (exitDensity (m^2)) (Ioi (m^2)) := by
    by_contra bad
    have e := exit_probability ha le_rfl
    rw [integral_undef bad,div_self (by positivity)] at e; exact zero_ne_one e
  have hi := ie.mono_set (Ioc_subset_Ioi_self (a:=m^2) (b:=u))
  have split : (∫ v in Ioc (m^2) u,exitDensity (m^2) v) = 1-weight (m^2) u := by
    have eq := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hi (ie.mono_set (Ioi_subset_Ioi hu))
    rw [Ioc_union_Ioi_eq_Ioi hu,exit_probability ha le_rfl,exit_probability ha hu,
      div_self (by positivity)] at eq
    rw [weight,if_neg low]; linarith
  have cap : D ≤ ∫ v in Ioc (m^2) u, unitRho m S 0*exitDensity (m^2) v := by
    have bound : (fun v => unitRho m S v*ballMark (arg v)^2*exitDensity (m^2) v)
        ≤ᵐ[volume.restrict (Ioc (m^2) u)] fun v => unitRho m S 0*exitDensity (m^2) v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have := ha.trans hv.1
      have hx : v≤S/4-m^2 := hv.2
      have hb : |ballMark (arg v)|≤1 :=
        (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)
      apply mul_le_mul_of_nonneg_right _ (by unfold exitDensity; positivity)
      apply le_trans _ (rho_comparison hp this.le (by linarith))
      apply mul_le_of_le_one_right (by unfold unitRho; positivity)
      simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
    have cm : Measurable ballMark := by
      have repr (x : ℝ) : ballMark x=(RestShell.cosineLaw x).re := by
        rw [RestShell.cosineLaw_real,Complex.ofReal_re]
      rw [funext repr]
      exact (Complex.continuous_re.comp (RestShell.cosineLaw_entire.continuous.comp Complex.continuous_ofReal)).measurable
    refine integral_mono_ae ?_ (hi.const_mul _) bound
    apply (hi.const_mul (unitRho m S 0)).mono'
      (by unfold unitRho exitDensity; exact (by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,bound] with v hv le
    have := ha.trans hv.1
    rw [norm_eq_abs,abs_of_nonneg (by unfold unitRho exitDensity; positivity)]
    exact le
  rw [integral_const_mul,split] at cap
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end UV.MeasuredFinish
