import UV.ContinueWilsonVisitBoundaryTransfer
import UV.ContinueWilsonFreeDecay
import UV.ContinueRelativeSoftShape

/-! The leading transverse Wilson contact on a cubic four-torus of physical
period 2πR. Fourier kernels below are per physical volume. -/

noncomputable section
open Real MeasureTheory Set Filter Finset
open UV.ContinueNormalHolonomy
open scoped Topology Matrix Matrix.Norms.L2Operator
namespace UV.WilsonSoft

/-- Gaussian image sum in one coordinate, including all windings. -/
def images (R t x : ℝ) := ∑' k : ℤ, exp (-((2*π*R*(k:ℝ)-x)^2/(4*t)))

private theorem images_theta {R t : ℝ} (hR : 0<R) (ht : 0<t) (x : ℝ) :
    images R t x = normalTheta (π^2*R^2/t) (x/(2*π*R)) := by
  unfold images normalTheta
  apply tsum_congr
  intro k
  congr 1
  field_simp
  ring

private theorem images_summable {R t : ℝ} (hR : 0<R) (ht : 0<t) (x : ℝ) :
    Summable (fun k : ℤ => exp (-((2*π*R*(k:ℝ)-x)^2/(4*t)))) := by
  let v := π^2*R^2/t
  let a := x/(2*π*R)
  have hv : 0<v := by dsimp [v]; positivity
  apply ((ExtendNativeHolonomy.normalWinding_gaussian_summable (half_pos hv)).mul_left (exp (v*a^2))).of_nonneg_of_le
    (fun _ => (exp_pos _).le)
  intro k
  rw [←exp_add,exp_le_exp]
  have e : (2*π*R*(k:ℝ)-x)^2/(4*t) = v*((k:ℝ)-a)^2 := by
    dsimp [v,a]
    field_simp
    ring
  rw [e]
  nlinarith [mul_nonneg hv.le (sq_nonneg ((k:ℝ)-2*a))]

private theorem images_mono_radius {R t x : ℝ} (hR : 1≤R) (ht : 0<t) (hx : x∈Icc (0:ℝ) 2) :
    images R t x ≤ images 1 t x := by
  apply (images_summable (zero_lt_one.trans_le hR) ht x).tsum_le_tsum _ (images_summable zero_lt_one ht x)
  intro k
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_one]
  have hx' := hx.1
  rcases le_or_gt k 0 with hk|hk
  · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    have a : 2*π*(k:ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hk'
    have b := mul_le_mul_of_nonpos_right hR a
    nlinarith [sq_nonneg (2*π*((k:ℝ))-x-(2*π*R*(k:ℝ)-x)),sq_nonneg (R-1),
      mul_self_le_mul_self (by linarith : 0≤x-2*π*(k:ℝ)) (by linarith only [b] : x-2*π*(k:ℝ)≤x-R*(2*π*(k:ℝ)))]
  · have hk' : 1≤(k:ℝ) := by exact_mod_cast show 1≤k by omega
    have a := mul_le_mul_of_nonneg_left hk' (by positivity : 0≤2*π)
    have b := mul_le_mul_of_nonneg_right hR (by positivity : 0≤2*π*(k:ℝ))
    apply pow_le_pow_left₀ (by linarith [hx.2,pi_gt_three]) _ 2
    linarith only [b]

/-- Four-dimensional image heat kernel at a displacement along one of the
four unit coordinate axes. The three orthogonal images are undisplaced. -/
def boxHeat (R t h : ℝ) := images R t h*(images R t 0)^3 / (4*π*t)^2

private theorem images_nonneg (R t h : ℝ) : 0 ≤ images R t h :=
  tsum_nonneg fun _ => (exp_pos _).le

theorem boxHeat_fourier {R t : ℝ} (hR : 0<R) (ht : 0<t) (h : ℝ) :
    boxHeat R t h = wilsonAxisHeat (t/R^2) (h/R) / (2*π*R)^4 := by
  have hs : 0<t/R^2 := by positivity
  have theta := normalTheta_poisson hs 0
  have zero : normalTheta (t/R^2) 0 =
      √(π/(t/R^2))*normalTheta (π^2/(t/R^2)) 0 := by
    simpa [normalTheta,neg_div] using theta
  rw [boxHeat,images_theta hR ht,images_theta hR ht,wilsonAxisHeat,zero]
  simp only [zero_div]
  rw [show π^2/(t/R^2) = π^2*R^2/t by field_simp,
    show h/R/(2*π)=h/(2*π*R) by ring]
  have hp := sq_sqrt (show 0≤π/(t/R^2) by positivity)
  have hp4 : √(π/(t/R^2))^4 = (π/(t/R^2))^2 := by rw [show 4=2*2 by decide,pow_mul,hp]
  have hh : (2*π*R)^4/(4*π*t)^2=(π/(t/R^2))^2 := by field_simp; ring
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_pow]
  have eq := (div_eq_iff (by positivity : (4*π*t)^2≠0)).mp (hh.trans hp4.symm)
  linear_combination (normalTheta (π^2*R^2/t) (h/(2*π*R))*(normalTheta (π^2*R^2/t) 0)^3) * eq

/-- The positive leading contact kernel uses the complete proper-time interval. -/
def boxKernel (R h : ℝ) := ∫ t in Ioi (0:ℝ), t*exp (-t)*boxHeat R t h

private theorem boxHeat_nonneg (R t h : ℝ) : 0≤boxHeat R t h :=
  div_nonneg (mul_nonneg (images_nonneg ..) (pow_nonneg (images_nonneg ..) _)) (sq_nonneg _)

private theorem boxHeat_measurable (R h : ℝ) : Measurable (fun t => boxHeat R t h) := by
  have im (x : ℝ) : Measurable (fun t => images R t x) := by
    have term (k : ℤ) : Measurable (fun t : ℝ => exp (-((2*π*R*(k:ℝ)-x)^2/(4*t)))) := by fun_prop
    have hm := (Measurable.nnreal_tsum (fun k => (term k).real_toNNReal)).coe_nnreal_real
    convert hm using 1
    funext t
    simp only [images,NNReal.coe_tsum,Real.coe_toNNReal _ (exp_pos _).le]
  exact ((im h).mul ((im 0).pow_const 3)).div (by fun_prop)

private theorem boxHeat_le_unit {R t h : ℝ} (hR : 1≤R) (ht : 0<t) (hh : h∈Icc (1:ℝ) 2) :
    boxHeat R t h ≤ boxHeat 1 t h := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul (images_mono_radius hR ht ⟨zero_le_one.trans hh.1,hh.2⟩)
      (pow_le_pow_left₀ (images_nonneg ..) (images_mono_radius hR ht (by norm_num : (0:ℝ)∈Set.Icc (0:ℝ) 2)) 3)
      (pow_nonneg (images_nonneg ..) 3) (images_nonneg ..)

theorem boxKernel_integrable {R h : ℝ} (hR : 1≤R) (hh : h∈Icc (1:ℝ) 2) :
    IntegrableOn (fun t => t*exp (-t)*boxHeat R t h) (Ioi 0) := by
  have ref := (wilson_displaced_integrable hh).div_const ((2*π)^4)
  apply ref.mono' ((measurable_id.mul measurable_id.neg.exp).mul (boxHeat_measurable R h)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [id_eq]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht.le (exp_pos _).le) (boxHeat_nonneg ..))]
  have cmp := boxHeat_le_unit hR ht hh
  rw [boxHeat_fourier zero_lt_one ht] at cmp
  simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left cmp (mul_nonneg ht.le (exp_pos _).le)

private def directImage (t : ℝ) := t * exp (-t) * (exp (-(4/(4*t))) / (4*π*t)^2)

private theorem directImage_le {R t h : ℝ} (hR : 1≤R) (ht : 0<t) (hh : h∈Icc (1:ℝ) 2) :
    directImage t ≤ t*exp (-t)*boxHeat R t h := by
  have unshift : 1 ≤ images R t 0 := by
    simpa [images] using (images_summable (zero_lt_one.trans_le hR) ht 0).le_tsum 0 (fun _ _ => (exp_pos _).le)
  have shift : exp (-(h^2/(4*t))) ≤ images R t h := by
    simpa [images] using (images_summable (zero_lt_one.trans_le hR) ht h).le_tsum 0 (fun _ _ => (exp_pos _).le)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht.le (exp_pos _).le)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h2 := pow_le_pow_left₀ (zero_le_one.trans hh.1) hh.2 2
  apply le_trans (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (by linarith only [h2] : h^2≤4) (by positivity)))) _
  exact shift.trans (le_mul_of_one_le_right (images_nonneg ..) (one_le_pow₀ unshift))

/-- The zero winding alone yields a strictly positive, volume-independent
lower bound after the proper-time integration. -/
theorem boxKernel_uniform_lower :
    ∃ c : ℝ, 0<c ∧ ∀ {R h : ℝ}, 1≤R → h∈Icc (1:ℝ) 2 → c≤boxKernel R h := by
  let c := ∫ t in Ioi (0:ℝ), directImage t
  have m : Measurable directImage := by unfold directImage; fun_prop
  have hp (t : ℝ) (ht : 0<t) : 0<directImage t := by unfold directImage; positivity
  have hi := (boxKernel_integrable (R := 1) le_rfl (h := 2) (by norm_num)).mono' m.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => by
      rw [Real.norm_of_nonneg (hp t ht).le]
      exact directImage_le le_rfl ht (by norm_num)))
  have cpos : 0<c := by
    rw [show c = ∫ t in Ioi (0:ℝ), directImage t by rfl,
      integral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hp t ht).le) hi]
    rw [Measure.restrict_apply' measurableSet_Ioi]
    exact (by simp : 0<volume (Ioo (0:ℝ) 1)).trans_le
      (measure_mono (fun t (ht : t∈Ioo (0:ℝ) 1) => ⟨(hp t ht.1).ne',ht.1⟩))
  exact ⟨c,cpos,fun hR hh => integral_mono_ae hi (boxKernel_integrable hR hh)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => directImage_le hR ht hh)⟩

/-- The heat trace on the actual Fourier modes k/R divided by the physical
four-volume is the same positive kernel on every transverse link axis. -/
theorem boxKernel_physical_trace {R : ℝ} (hR : 0<R) (h : ℝ) (j : Fin 4) :
    boxKernel R h = ∫ t in Ioi (0:ℝ), t*exp (-t) *
      ((∑' k : Fin 4 → ℤ, exp (-t*(∑ i, ((k i:ℝ)/R)^2))*cos (((k j:ℝ)/R)*h)) / (2*π*R)^4) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0<t := ht
  rw [boxHeat_fourier hR ht,wilson_heat_four_lattice (div_pos ht0 (sq_pos_of_pos hR)) (h/R) j]
  congr 2
  apply tsum_congr
  intro k
  simp_rw [div_pow,←Finset.sum_div]
  ring_nf

/-- Two independent transverse boundary insertions sample the same depth.
Their averaged transfer tends to one along every sequence of soft momenta,
including unbounded depth support and an optional zero-depth atom. -/
theorem averaged_soft_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ L ∂μ, 0≤L) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => ∫ L, (wilsonBoundaryTransfer L ((q n)^2))^2 ∂μ) atTop (𝓝 1) := by
  have limsq := hq.pow 2
  simp only [zero_pow (by decide : (2:ℕ)≠0)] at limsq
  have meas (z : ℝ) (hz : 0≤z) : AEStronglyMeasurable (fun L => wilsonBoundaryTransfer L z) μ := by
    let f := fun L : ℝ => if L=0 ∨ z=0 then (1:ℝ) else (1-exp (-(L*z)))/(L*z)
    have mf : Measurable f := by
      unfold f
      apply Measurable.ite _ measurable_const (by fun_prop)
      by_cases h : z=0 <;> simp [h]
    apply mf.aestronglyMeasurable.congr
    filter_upwards [hμ] with L hL
    rcases hL.eq_or_lt with h|h
    · simp [←h,f,wilsonBoundaryTransfer]
    rcases hz.eq_or_lt with e|e
    · simp [←e,f,wilsonBoundaryTransfer,h.ne']
    · simp [f,h.ne',e.ne',wilson_boundary_transfer_formula h e]
  have hlim : Tendsto (fun n => ∫ L, (wilsonBoundaryTransfer L ((q n)^2))^2 ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (1:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (meas _ (sq_nonneg _)).pow 2) (integrable_const _)
    · intro n
      filter_upwards [hμ] with L hL
      obtain ⟨hl,hu⟩ := wilson_boundary_transfer_range hL (sq_nonneg (q n))
      change ‖wilsonBoundaryTransfer L ((q n)^2)^2‖ ≤ 1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa using pow_le_pow_left₀ ((exp_pos _).le.trans hl) hu 2
    · filter_upwards [hμ] with L hL
      have exlim : Tendsto (fun n => exp (-(L*(q n)^2))) atTop (𝓝 1) := by
        simpa using (continuous_exp.tendsto (-(L*0))).comp (limsq.const_mul L).neg
      have := tendsto_of_tendsto_of_tendsto_of_le_of_le exlim (tendsto_const_nhds (x:=(1:ℝ)))
        (fun n => (wilson_boundary_transfer_range hL (sq_nonneg (q n))).1)
        (fun n => (wilson_boundary_transfer_range hL (sq_nonneg (q n))).2)
      simpa using this.pow 2
  simpa using hlim

private def phase (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)

/-- A plane wave transverse to the unit link axis has constant phase
along that whole translated link. Its two independent complex source
amplitudes have opposite wave numbers. -/
def orientedPhase (σ e h k a : ℝ) (zp zm : ℂ) : ℂ :=
  phase (σ*k*h)*Complex.exp ((-Complex.I*(σ:ℂ)*e*h)*(zp*phase a+zm*phase (-a)))

theorem transverse_phase_contact (σ e h k a : ℝ) (hσ : σ^2=1) :
    deriv (fun zp : ℂ => deriv (fun zm : ℂ => orientedPhase σ e h k a zp zm) 0) 0 =
      -((e^2*h^2:ℝ):ℂ)*phase (σ*k*h) := by
  let A := -Complex.I*(σ:ℂ)*e*h
  have first (zp : ℂ) : deriv (fun zm : ℂ => orientedPhase σ e h k a zp zm) 0 =
      phase (σ*k*h) * (Complex.exp (A*(zp*phase a)) * (A*phase (-a))) := by
    have inner := ((hasDerivAt_id (0:ℂ)).mul_const (phase (-a))).const_add (zp * phase a)
    have d := ((inner.const_mul A).cexp).const_mul (phase (σ*k*h))
    simpa [orientedPhase,A] using d.deriv
  simp_rw [first]
  have d := ((((((hasDerivAt_id (0:ℂ)).mul_const (phase a)).const_mul A).cexp).mul_const
    (A*phase (-a))).const_mul (phase (σ*k*h))).deriv
  dsimp at d
  simp only [zero_mul,mul_zero,Complex.exp_zero,one_mul] at d
  rw [d]
  have invpair : phase a*phase (-a)=1 := by
    rw [phase,phase,←Complex.exp_add]
    simp
  have hs : (σ:ℂ)^2=1 := by exact_mod_cast hσ
  dsimp only [A]
  push_cast
  calc
    _ = Complex.I^2 * (σ:ℂ)^2 * (phase a*phase (-a)) * ((e:ℂ)^2*(h:ℂ)^2) * phase (σ*k*h) := by ring
    _ = _ := by rw [Complex.I_sq,hs,invpair]; ring

/-- Both signed Wilson hops carry the four-spin trace. The gamma terms
cancel and the relative sign comes from the two electric derivatives. -/
theorem transverse_spin_contact (e w h k a : ℝ) (j : Fin 4) :
    let D := fun σ : ℝ => deriv (fun zp : ℂ =>
      deriv (fun zm : ℂ => orientedPhase σ e h k a zp zm) 0) 0
    (D 1 • wilsonVisitSpin j 1 h w + D (-1) • wilsonVisitSpin j (-1) h w).trace =
      ((4*e^2*h^2*w*cos (k*h):ℝ):ℂ) := by
  intro D
  have a1 := transverse_phase_contact 1 e h k a (by norm_num)
  have a2 := transverse_phase_contact (-1) e h k a (by norm_num)
  change D 1 = _ at a1
  change D (-1) = _ at a2
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,wilson_visit_spin_trace,
    wilson_visit_spin_trace,a1,a2]
  have pair (y : ℝ) : phase y + phase (-y) = 2*(cos y:ℂ) := by
    simp only [phase,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  simp only [one_mul,neg_one_mul,show -k*h=-(k*h) by ring,smul_eq_mul]
  push_cast
  have ph := pair (k*h)
  push_cast at ph
  linear_combination (2*(e:ℂ)^2*(h:ℂ)^2*(w:ℂ)) * ph

/-- Uniform mass threshold for the negative sign, for any independently
bounded exchange-plus-contact remainder with the displayed source scaling. -/
theorem leading_dominates_remainder {w : ℝ} (hw : 0<w) (C : ℝ) :
    ∃ M₀ c : ℝ, 0<M₀ ∧ 0<c ∧ ∀ {R h M e x : ℝ}, 1≤R → h∈Icc (1:ℝ) 2 →
      M₀≤M → |x|≤C*e^2/M^2 →
      -(4*e^2*w*h^2/M)*boxKernel R h + x ≤ -(c*e^2/M) := by
  obtain ⟨K,hK,H⟩ := boxKernel_uniform_lower
  let c := 2*w*K
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨max 1 (C/c),c,zero_lt_one.trans_le (le_max_left ..),hc,?_⟩
  intro R h M e x hR hh hM hx
  have Mpos : 0<M := zero_lt_one.trans_le ((le_max_left ..).trans hM)
  have CM : C≤c*M := by
    have s := (div_le_iff₀ hc).mp ((le_max_right ..).trans hM)
    linarith
  have low : K≤h^2*boxKernel R h := (H hR hh).trans
    (le_mul_of_one_le_left (hK.le.trans (H hR hh)) (one_le_pow₀ hh.1))
  have xu : x≤c*e^2/M := by
    apply ((le_abs_self x).trans hx).trans
    rw [div_le_div_iff₀ (sq_pos_of_pos Mpos) Mpos]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right CM (sq_nonneg e)) Mpos.le]
  have s := mul_le_mul_of_nonneg_left low (show 0 ≤ 4*e^2*w/M by positivity)
  dsimp [c] at xu ⊢
  linear_combination s + xu

private def latticeEnergy (R : ℝ) (k : Fin 4 → ℤ) := ∑ i, ((k i:ℝ)/R)^2

/-- Reference inverse with its factor of (m+4w) removed. -/
def referenceLine (R : ℝ) (k : Fin 4 → ℤ) := (1+latticeEnergy R k)⁻¹^2

private theorem heat_budget {R t : ℝ} (hR : 1≤R) (ht : 0<t) (s : Finset (Fin 4 → ℤ)) :
    ∑ k ∈ s, exp (-t*latticeEnergy R k) ≤
      (normalTheta 1 0)^4*R^4*(1+π^2/t^2) := by
  let v := t/R^2
  have Rpos := zero_lt_one.trans_le hR
  have hv : 0<v := div_pos ht (sq_pos_of_pos Rpos)
  have g := contact_gaussian_sum hv
  have hsum := g.1.sum_le_tsum s (fun _ _ => (exp_pos _).le)
  have eq (k : Fin 4 → ℤ) : -t*latticeEnergy R k = -v*(∑ i,(k i:ℝ)^2) := by
    simp only [v,latticeEnergy,div_pow,←Finset.sum_div]
    ring
  simp_rw [eq]
  apply hsum.trans
  rw [g.2]
  have hN : 0≤normalTheta v 0 := tsum_nonneg fun _ => (exp_pos _).le
  have theta : 0≤normalTheta 1 0 := tsum_nonneg fun _ => (exp_pos _).le
  by_cases small : v≤1
  · have H := pow_le_pow_left₀ hN (contact_theta_small hv small).2 4
    rw [mul_pow,show √(π/v)^4=(π/v)^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt (by positivity)]] at H
    apply H.trans
    have e : (π/v)^2=R^4*(π^2/t^2) := by dsimp [v]; field_simp
    rw [e]
    nlinarith only [mul_nonneg (pow_nonneg theta 4) (pow_nonneg Rpos.le 4)]
  · have hv1 := le_of_not_ge small
    have m : normalTheta v 0 ≤ normalTheta 1 0 := by
      unfold normalTheta
      simp only [sub_zero,neg_mul]
      apply (ExtendNativeHolonomy.normalWinding_gaussian_summable hv).tsum_le_tsum _ (ExtendNativeHolonomy.normalWinding_gaussian_summable zero_lt_one)
      intro k
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hv1 (sq_nonneg (k:ℝ))]
    refine (pow_le_pow_left₀ hN m 4).trans ?_
    exact (le_mul_of_one_le_right (pow_nonneg theta _) (one_le_pow₀ hR)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

set_option maxHeartbeats 600000 in
/-- Uniform, volume-normalized reciprocal-lattice budget for the two inverse
lines. The estimate includes the entire charged lattice and every allowed
translation of the second line by a photon momentum. -/
theorem reference_exchange_budget :
    ∃ C : ℝ, 0≤C ∧ ∀ {R : ℝ}, 1≤R → ∀ q : Fin 4 → ℤ,
      let g := fun k => referenceLine R k * referenceLine R (k+q)
      Summable g ∧ (∑' k, g k) / (2*π*R)^4 ≤ C := by
  let N := (normalTheta 1 0)^4
  let B := N*(6+π^2)/6
  have hN : 0≤N := by dsimp [N]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B/(2*π)^4,by positivity,?_⟩
  intro R hR q g
  have hR0 := zero_lt_one.trans_le hR
  let f := referenceLine R
  let F (k : Fin 4 → ℤ) := UV.RelativeSoft.expMonomial (1+latticeEnergy R k) 3
  have E0 (k : Fin 4 → ℤ) : 0<1+latticeEnergy R k := by unfold latticeEnergy; positivity
  have hF (k : Fin 4 → ℤ) := UV.RelativeSoft.exp_monomial_integrable (E0 k) 3
  have Fval (k : Fin 4 → ℤ) : (∫ t in Ioi (0:ℝ), F k t)=6*(f k)^2 := by
    rw [UV.RelativeSoft.exp_monomial_integral (E0 k) 3]
    norm_num [f,referenceLine]
    ring
  let major := fun t => N*R^4 * (UV.RelativeSoft.expMonomial 1 3 t + π^2*UV.RelativeSoft.expMonomial 1 1 t)
  have hi := ((UV.RelativeSoft.exp_monomial_integrable zero_lt_one 3).add ((UV.RelativeSoft.exp_monomial_integrable zero_lt_one 1).const_mul (π^2))).const_mul (N*R^4)
  have val : (∫ t in Ioi (0:ℝ),major t) = N*R^4*(6+π^2) := by
    unfold major
    rw [integral_const_mul,integral_add (UV.RelativeSoft.exp_monomial_integrable zero_lt_one 3) ((UV.RelativeSoft.exp_monomial_integrable zero_lt_one 1).const_mul _),
      integral_const_mul,UV.RelativeSoft.exp_monomial_integral zero_lt_one 3,UV.RelativeSoft.exp_monomial_integral zero_lt_one 1]
    norm_num
  have bound (s : Finset (Fin 4 → ℤ)) : ∑ k ∈ s, f k^2 ≤ B*R^4 := by
    have lu : (∫ t in Ioi (0:ℝ), ∑ k ∈ s,F k t) ≤ ∫ t in Ioi (0:ℝ),major t := by
      apply integral_mono_ae (integrable_finset_sum s (fun i _ => hF i)) hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h := mul_le_mul_of_nonneg_left (heat_budget hR ht s) (show 0≤t^3*exp (-t) by exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (exp_pos _).le)
      have prod (k) : F k t=(t^3*exp (-t))*exp (-t*latticeEnergy R k) := by
        dsimp only [F,UV.RelativeSoft.expMonomial]
        rw [mul_assoc,←exp_add]
        congr 2
        ring
      change ∑ k ∈ s, F k t ≤ major t
      simp_rw [prod]
      rw [←Finset.mul_sum]
      apply h.trans_eq
      unfold major UV.RelativeSoft.expMonomial N
      field_simp [show t≠0 from (show 0<t from ht).ne']
    rw [integral_finset_sum s (fun k _ => hF k),val] at lu
    change (∑ k ∈ s, (∫ t in Ioi (0:ℝ), F k t)) ≤ N*R^4*(6+π^2) at lu
    simp_rw [Fval] at lu
    rw [←Finset.mul_sum] at lu
    dsimp [B]
    linear_combination lu/6
  have hs := summable_of_sum_le (fun k => sq_nonneg (f k)) bound
  have b := hs.tsum_le_of_sum_le bound
  let shift := Equiv.addRight q
  have hs' : Summable (fun k => (f (k+q))^2) := shift.summable_iff.mpr hs
  have eq : (∑' k, f (k+q)^2) = ∑' k, f k^2 := shift.tsum_eq (fun k => f k^2)
  have gn (k) : 0≤g k := by dsimp [g,referenceLine]; positivity
  have gub (k) : g k ≤ (f k^2+f (k+q)^2)/2 := by
    dsimp [g,f]; nlinarith only [sq_nonneg (referenceLine R k-referenceLine R (k+q))]
  have gs := ((hs.add hs').div_const 2).of_nonneg_of_le gn gub
  refine ⟨gs,?_⟩
  have hb := gs.tsum_le_tsum gub ((hs.add hs').div_const 2)
  rw [tsum_div_const,hs.tsum_add hs',eq] at hb
  apply (div_le_div_of_nonneg_right (hb.trans (by linarith : (_+_)/2≤B*R^4)) (by positivity)).trans_eq
  field_simp


/-- Fourier coefficient of the n-th transverse-link electric derivative,
after extracting the net momentum shift of its external plane waves. -/
def linkMode (j : Fin 4) (w k h e : ℝ) (n : ℕ) : DiracMatrix :=
  let F := fun σ : ℝ => (phase (σ*k*h)*(-Complex.I*(σ:ℂ)*e*h)^n) • wilsonVisitSpin j σ h w
  F 1 + F (-1)

private theorem spin_bound (j : Fin 4) {σ h w : ℝ} (hs : |σ|=1) (hh : 1≤h) (hw : 0≤w) :
    ‖wilsonVisitSpin j σ h w‖ ≤ (1+w)/2 := by
  have gam : ‖euclideanGamma j‖=1 := by
    simpa only [osAxis,diracSlash_single,one_smul,Complex.ofReal_one,EuclideanSpace.norm_single,norm_one]
      using wilson_slash_opnorm (osAxis j).val
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,norm_one,gam,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,hs,abs_of_nonneg hw,
    abs_of_pos (show 0<2*h by linarith),abs_of_pos (by norm_num : 0<(2:ℝ))]
  have b := one_div_le_one_div_of_le (by norm_num : 0<(2:ℝ)) (by linarith only [hh] : 2 ≤ 2*h)
  linarith

theorem linkMode_bound (j : Fin 4) {w h : ℝ} (hw : 0≤w) (hh : h∈Icc (1:ℝ) 2)
    (e k : ℝ) (n : ℕ) :
    ‖linkMode j w k h e n‖ ≤ (1+w)*(2*|e|)^n := by
  let W (σ : ℝ) := (phase (σ*k*h)*(-Complex.I*(σ:ℂ)*e*h)^n) • wilsonVisitSpin j σ h w
  have term (σ : ℝ) (hs : |σ|=1) : ‖W σ‖ ≤ (2*|e|)^n * ((1+w)/2) := by
    dsimp only [W,phase]
    rw [norm_smul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_pow,norm_mul,norm_mul,norm_mul,
      norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,hs,one_mul,abs_of_nonneg (zero_le_one.trans hh.1)]
    exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (zero_le_one.trans hh.1))
      (by nlinarith only [mul_le_mul_of_nonneg_left hh.2 (abs_nonneg e)]) n)
      (spin_bound j hs hh.1 hw) (norm_nonneg _) (by positivity)
  apply (norm_add_le (W 1) (W (-1))).trans
  linarith only [term 1 (by norm_num),term (-1) (by norm_num)]

/-- Resolvent estimate at a single mode, with its full four-component
inverse. The hypotheses bound the actual zero-field hopping matrix. -/
theorem physical_inverse {M a B : ℝ} (hM : 0<M) (ha : 0<a) (ha1 : a≤1)
    (T : DiracMatrix) (hT : ‖T‖≤B) (small : 2*B≤M) :
    let S := (((M/a:ℝ):ℂ) • (1:DiracMatrix) + T)⁻¹
    ‖S‖≤2*a/M ∧ ‖S-((a/M:ℝ):ℂ) • 1‖ ≤ 2*B*(a/M)^2 := by
  intro S
  let z := a/M
  let A := -((z:ℂ) • T)
  have hz : 0<z := div_pos ha hM
  have hA : ‖A‖=z*‖T‖ := by dsimp only [A]; rw [norm_neg,norm_smul,Complex.norm_real,Real.norm_of_nonneg hz.le]
  have B0 := (norm_nonneg T).trans hT
  have hzB : z*B≤1/2 := by
    dsimp [z]; rw [div_mul_eq_mul_div,div_le_iff₀ hM]
    nlinarith only [small,mul_le_mul_of_nonneg_right ha1 B0]
  have hAl : ‖A‖≤1/2 := hA ▸ (mul_le_mul_of_nonneg_left hT hz.le).trans hzB
  have hA1 : ‖A‖<1 := by linarith
  let G := Ring.inverse (1-A)
  have hu : IsUnit (1-A) := (Units.oneSub A hA1).isUnit
  have cancel : (1-A)*G=1 := Ring.mul_inverse_cancel _ hu
  have gb : ‖G‖≤2 := by
    dsimp [G]
    rw [NormedRing.inverse_one_sub A hA1]
    have t := tsum_geometric_le_of_norm_lt_one A hA1
    rw [norm_one,sub_self,zero_add] at t
    apply t.trans
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have D : (((M/a:ℝ):ℂ) • (1:DiracMatrix) + T) * ((z:ℂ) • G) = 1 := by
    have zm : (z:ℂ)*((M/a:ℝ):ℂ)=1 := by exact_mod_cast (show z*(M/a)=1 by dsimp [z]; field_simp)
    rw [mul_smul_comm]
    rw [←smul_mul_assoc,smul_add,smul_smul,zm,one_smul]
    simpa [A] using cancel
  have Sinv : S=(z:ℂ) • G := Matrix.inv_eq_right_inv D
  have normG : ‖S‖ ≤ 2*a/M := by
    rw [Sinv,norm_smul,Complex.norm_real,Real.norm_of_nonneg hz.le]
    convert mul_le_mul_of_nonneg_left gb hz.le using 1
    dsimp [z]
    ring
  refine ⟨normG,?_⟩
  have diff : G-1=A*G := by rw [sub_mul,one_mul] at cancel; abel_nf at cancel ⊢; rw [←cancel]; abel
  rw [Sinv,←smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hz.le,diff]
  apply (mul_le_mul_of_nonneg_left (norm_mul_le A G) hz.le).trans
  rw [hA]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hT hz.le) gb (norm_nonneg G) (mul_nonneg hz.le B0)) hz.le).trans_eq
  dsimp only [z]
  ring

/-- All eight oriented zero-field hops, with the actual physical momentum k/R. -/
def boxHop (R w : ℝ) (h : Fin 4 → ℝ) (k : Fin 4 → ℤ) : DiracMatrix :=
  ∑ j, linkMode j w ((k j:ℝ)/R) (h j) 0 0

def boxLine (R M w : ℝ) (h : Fin 4 → ℝ) (k : Fin 4 → ℤ) : DiracMatrix :=
  (((M/referenceLine R k:ℝ):ℂ) • (1:DiracMatrix)+boxHop R w h k)⁻¹

/-- Bounds for the physical g=1 inverse and its principal-line remainder. -/
theorem boxLine_bounds {R M w : ℝ} (hM : 0<M) (hw : 0≤w) (small : 8*(1+w)≤M)
    (h : Fin 4 → ℝ) (hh : ∀ i, h i∈Icc (1:ℝ) 2) (k : Fin 4 → ℤ) :
    let a := referenceLine R k
    ‖boxLine R M w h k‖ ≤ 2*a/M ∧
      ‖boxLine R M w h k-((a/M:ℝ):ℂ) • 1‖ ≤ 8*(1+w)*(a/M)^2 := by
  intro a
  have enz : 0≤latticeEnergy R k := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have apos : 0<a := by dsimp [a,referenceLine]; positivity
  have ale : a ≤ 1 := by
    dsimp only [a,referenceLine]
    apply pow_le_one₀ (by positivity)
    exact inv_le_one_of_one_le₀ (by linarith only [enz])
  have hop : ‖boxHop R w h k‖ ≤ 4*(1+w) := by
    apply (norm_sum_le _ _).trans
    have bound (j : Fin 4) := linkMode_bound j hw (hh j) 0 ((k j:ℝ)/R) 0
    simpa [mul_add] using (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => bound j)
  obtain ⟨S,E⟩ := physical_inverse hM apos ale _ hop (by linarith only [small])
  exact ⟨S,E.trans_eq (by ring)⟩

/-- Exchange and direct-contact remainder of the two marked traces after
extracting the free principal line in the contact. -/
def remainderTerms (R M w e : ℝ) (h : Fin 4 → ℝ) (j : Fin 4) (q k : Fin 4 → ℤ) : ℂ :=
  let S := boxLine R M w h
  let P := ((referenceLine R k/M:ℝ):ℂ) • (1:DiracMatrix)
  let T := fun n (l : Fin 4 → ℤ) => linkMode j w ((l j:ℝ)/R) (h j) e n
  (S k * T 1 k * S (k+q) * T 1 (k+q)).trace - ((S k-P)*T 2 k).trace

/-- Absolute full-mode sum of the actual four-spin exchange and direct-contact
remainder, per growing box volume. The constant is independent of R, h,
the external wave number and the mass throughout the stated large-mass range.
The determinant differentiation is a separate identification. -/
theorem actual_remainder_budget {w : ℝ} (hw : 0≤w) :
    ∃ C : ℝ, 0≤C ∧ ∀ {R M : ℝ}, 1≤R → 8*(1+w)≤M → ∀ (e : ℝ) (h : Fin 4 → ℝ),
      (∀ i, h i∈Icc (1:ℝ) 2) → ∀ (j : Fin 4) (q : Fin 4 → ℤ),
      let r := remainderTerms R M w e h j q
      Summable (fun k => ‖r k‖) ∧ (∑' k, ‖r k‖)/(2*π*R)^4 ≤ C*e^2/M^2 := by
  obtain ⟨B,B0,H⟩ := reference_exchange_budget
  refine ⟨192*(1+w)^2*B,by positivity,?_⟩
  intro R M hR small e h hh j q r
  have hM : 0<M := by linarith
  have hR0 := zero_lt_one.trans_le hR
  let a := referenceLine R
  let S := boxLine R M w h
  let T := fun n (k : Fin 4 → ℤ) => linkMode j w ((k j:ℝ)/R) (h j) e n
  let C := (1+w)^2*e^2/M^2
  have C0 : 0≤C := by dsimp [C]; positivity
  have aa (k : Fin 4 → ℤ) : 0≤a k := by dsimp [a,referenceLine]; positivity
  have Sb (k) := boxLine_bounds (R := R) hM hw small h hh k
  have Tb (k : Fin 4 → ℤ) (n : ℕ) := linkMode_bound j hw (hh j) e ((k j:ℝ)/R) n
  let x := fun k => a k*a (k+q)
  let y := fun k => a k*a k
  have hb (k) : ‖r k‖ ≤ (64*C*x k + 128*C*y k) := by
    apply (norm_sub_le _ _).trans
    have multi {A D : DiracMatrix} {u v : ℝ} (hu : ‖A‖≤u) (hv : ‖D‖≤v) :
        ‖A*D‖≤u*v := (norm_mul_le ..).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
    have ex := (wilson_trace_le_opnorm _).trans (mul_le_mul_of_nonneg_left
      (multi (multi (multi (Sb k).1 (Tb k 1)) (Sb (k+q)).1) (Tb (k+q) 1)) (by norm_num : (0:ℝ)≤4))
    have ct := (wilson_trace_le_opnorm _).trans (mul_le_mul_of_nonneg_left
      (multi (Sb k).2 (Tb k 2)) (by norm_num : (0:ℝ)≤4))
    apply (add_le_add ex ct).trans_eq
    dsimp only [C,x,y,a]
    simp only [pow_one]
    have hs : |e|^2=e^2 := sq_abs e
    ring_nf
    simp only [hs]
    ring
  obtain ⟨sx,bx⟩ := H hR q
  obtain ⟨sy,byy⟩ := H hR 0
  change Summable x at sx
  have sy' : Summable y := by simpa [y,a] using sy
  have by' : (∑' k, y k)/(2*π*R)^4≤B := by simpa [y,a] using byy
  change (∑' k, x k)/(2*π*R)^4≤B at bx
  have su := (sx.mul_left (64*C)).add (sy'.mul_left (128*C))
  have sr := su.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨sr,?_⟩
  have le := sr.tsum_le_tsum hb su
  rw [(sx.mul_left _).tsum_add (sy'.mul_left _),tsum_mul_left,tsum_mul_left] at le
  apply (div_le_div_of_nonneg_right le (by positivity)).trans
  have Hx := mul_le_mul_of_nonneg_left bx (show 0≤64*C by positivity)
  have Hy := mul_le_mul_of_nonneg_left by' (show 0≤128*C by positivity)
  dsimp only [C] at *
  linear_combination Hx + Hy


/-- The extracted principal contact uses exactly the second link mode appearing
in the remainder. Its spin trace carries both orientations. -/
theorem second_mode_trace (j : Fin 4) (w k h e : ℝ) :
    (linkMode j w k h e 2).trace = ((4*e^2*h^2*w*cos (k*h):ℝ):ℂ) := by
  let D := fun σ : ℝ => deriv (fun zp : ℂ =>
    deriv (fun zm : ℂ => orientedPhase σ e h k 0 zp zm) 0) 0
  have pair (σ : ℝ) (hs : σ^2=1) :
      phase (σ*k*h)*(-Complex.I*(σ:ℂ)*e*h)^2 = D σ := by
    have s := transverse_phase_contact σ e h k 0 hs
    change D σ = _ at s
    rw [s]
    have hc : (σ:ℂ)^2 = 1 := by exact_mod_cast hs
    simp only [mul_pow,neg_sq,Complex.I_sq,hc,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  dsimp only [linkMode]
  rw [pair 1 (by norm_num),pair (-1) (by norm_num)]
  exact transverse_spin_contact e w h k 0 j

theorem reference_contact_trace {R M : ℝ} (hR : 0<R) (w e h : ℝ) (j : Fin 4) :
    (∫ t in Ioi (0:ℝ), t*exp (-t) *
      ((∑' k : Fin 4 → ℤ, exp (-t*(∑ i, ((k i:ℝ)/R)^2))*
        (linkMode j w ((k j:ℝ)/R) h e 2).trace.re) / (2*π*R)^4))/M =
      (4*e^2*w*h^2/M)*boxKernel R h := by
  rw [boxKernel_physical_trace hR h j]
  let c := 4*e^2*h^2*w
  simp only [second_mode_trace,Complex.ofReal_re]
  have f (t : ℝ) (k : Fin 4 → ℤ) :
      exp (-t*(∑ i, ((k i:ℝ)/R)^2))*(4*e^2*h^2*w*cos (((k j:ℝ)/R)*h)) =
        c*(exp (-t*(∑ i, ((k i:ℝ)/R)^2))*cos (((k j:ℝ)/R)*h)) := by dsimp [c]; ring
  simp_rw [f,tsum_mul_left]
  have Int (t : ℝ) (a : ℝ) : t*exp (-t)*(c*a/(2*π*R)^4) = c*(t*exp (-t)*(a/(2*π*R)^4)) := by ring
  simp_rw [Int]
  rw [integral_const_mul]
  dsimp [c]
  ring

/-- The real part of the two Fourier-routed traces with the off-diagonal
proper-time prescription used only for the principal term of the contact. -/
def routedResponse (R M w e : ℝ) (h : Fin 4 → ℝ) (j : Fin 4) (q : Fin 4 → ℤ) :=
  -(4*e^2*w*(h j)^2/M)*boxKernel R (h j) +
    (∑' k, remainderTerms R M w e h j q k).re/(2*π*R)^4

theorem routed_response_sign {w : ℝ} (hw : 0<w) :
    ∃ M₀ c : ℝ, 0<M₀ ∧ 0<c ∧ ∀ {R M : ℝ}, 1≤R → M₀≤M → ∀ (e : ℝ) (h : Fin 4 → ℝ),
      (∀ i, h i∈Icc (1:ℝ) 2) → ∀ j q, routedResponse R M w e h j q ≤ -(c*e^2/M) := by
  obtain ⟨C,_,err⟩ := actual_remainder_budget hw.le
  obtain ⟨M₁,c,hm,hc,dom⟩ := leading_dominates_remainder hw C
  refine ⟨max M₁ (8*(1+w)),c,hm.trans_le (le_max_left ..),hc,?_⟩
  intro R M hR hM e h hh j q
  have rv : 0<(2*π*R)^4 := pow_pos (mul_pos (by positivity) (zero_lt_one.trans_le hR)) _
  obtain ⟨hs,ub⟩ := err hR ((le_max_right ..).trans hM) e h hh j q
  apply dom hR (hh j) ((le_max_left ..).trans hM)
  rw [abs_div,abs_of_pos rv]
  exact (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (norm_tsum_le_tsum_norm hs)) rv.le).trans ub

private theorem boxKernel_measurable (R : ℝ) : Measurable (boxKernel R) := by
  have meas (f : ℝ × ℝ → ℝ) (hf : Measurable f) : Measurable (fun z : ℝ × ℝ => images R z.2 (f z)) := by
    have term (k : ℤ) : Measurable (fun z : ℝ × ℝ => exp (-((2*π*R*(k:ℝ)-f z)^2/(4*z.2)))) := by fun_prop
    have lim := (Measurable.nnreal_tsum (fun k => (term k).real_toNNReal)).coe_nnreal_real
    convert lim using 1
    funext z
    simp only [images,NNReal.coe_tsum,Real.coe_toNNReal _ (exp_pos _).le]
  have im := meas Prod.fst measurable_fst
  have zero := meas (fun _ => 0) measurable_const
  have integrand : Measurable (fun z : ℝ × ℝ => z.2*exp (-z.2)*boxHeat R z.2 z.1) :=
    (measurable_snd.mul measurable_snd.neg.exp).mul
      ((im.mul (zero.pow_const 3)).div (by fun_prop))
  exact (integrand.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable

theorem boxKernel_uniform_upper :
    ∃ K : ℝ, 0≤K ∧ ∀ {R h : ℝ}, 1≤R → h∈Icc (1:ℝ) 2 → |boxKernel R h|≤K := by
  obtain ⟨K,hK⟩ := wilson_displaced_bounded
  refine ⟨|K|/(2*π)^4,by positivity,?_⟩
  intro R h hR hh
  have non : 0≤boxKernel R h := integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    mul_nonneg (mul_nonneg ht.le (exp_pos _).le) (boxHeat_nonneg ..))
  rw [abs_of_nonneg non]
  apply le_trans _ (div_le_div_of_nonneg_right
    (((le_abs_self (wilsonDisplacedKernel h)).trans (hK h hh)).trans (le_abs_self K)) (by positivity))
  rw [wilsonDisplacedKernel,←integral_div]
  apply integral_mono_ae (boxKernel_integrable hR hh) ((wilson_displaced_integrable hh).div_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have cmp := boxHeat_le_unit hR ht hh
  rw [boxHeat_fourier zero_lt_one ht] at cmp
  simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left cmp (mul_nonneg ht.le (exp_pos _).le)

local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem remainder_measurable (R M w e : ℝ) (j : Fin 4) (q k : Fin 4 → ℤ) :
    Measurable (fun h : Fin 4 → ℝ => remainderTerms R M w e h j q k) := by
  have L (l : Fin 4 → ℤ) (n : ℕ) (i : Fin 4) (e' : ℝ) :
      Measurable (fun h : Fin 4 → ℝ => linkMode i w ((l i:ℝ)/R) (h i) e' n) := by
    dsimp only [linkMode,phase,wilsonVisitSpin]
    fun_prop
  have S (l : Fin 4 → ℤ) : Measurable (fun h => boxLine R M w h l) := by
    let D := fun h : Fin 4 → ℝ => (((M/referenceLine R l:ℝ):ℂ) • (1:DiracMatrix) + boxHop R w h l)
    have meas : Measurable D := measurable_const.add (Finset.measurable_sum _ (fun i _ => L l 0 i 0))
    have det : Continuous (fun A : DiracMatrix => A.det) := continuous_id.matrix_det
    have adj : Continuous (fun A : DiracMatrix => A.adjugate) := continuous_id.matrix_adjugate
    change Measurable (fun h => (D h)⁻¹)
    simp_rw [Matrix.inv_def,Ring.inverse_eq_inv]
    exact (det.measurable.comp meas).inv.smul (adj.measurable.comp meas)
  have tr : Continuous (fun A : DiracMatrix => A.trace) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
  exact ((tr.measurable.comp ((((S k).mul (L k 1 j e)).mul (S (k+q))).mul
    (L (k+q) 1 j e)))).sub (tr.measurable.comp (((S k).sub measurable_const).mul (L k 2 j e)))

/-- The history average exists for every normalized length law on the allowed
cube, even when its law varies with box size. -/
theorem routed_response_integrable {R M w : ℝ} (hR : 1≤R) (hw : 0≤w) (hm : 8*(1+w)≤M)
    (e : ℝ) (j : Fin 4) (q : Fin 4 → ℤ) (ν : Measure (Fin 4 → ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ i, h i∈Icc (1:ℝ) 2) :
    Integrable (fun h => routedResponse R M w e h j q) ν := by
  obtain ⟨K,hK,uk⟩ := boxKernel_uniform_upper
  obtain ⟨C,hC,ub⟩ := actual_remainder_budget hw
  let r := fun (h : Fin 4 → ℝ) (k : Fin 4 → ℤ) => remainderTerms R M w e h j q k
  have f : Measurable (fun z : (Fin 4 → ℝ) × (Fin 4 → ℤ) => r z.1 z.2) := by
    apply measurable_from_prod_countable_left
    intro k
    exact remainder_measurable R M w e j q k
  have hm' : 0<M := by linarith
  have hR' : 0<R := zero_lt_one.trans_le hR
  have hv : 0<(2*π*R)^4 := by positivity
  have sm : AEStronglyMeasurable (fun h => ∑' k, r h k) ν := by
    apply (f.stronglyMeasurable.integral_prod_right' (ν := Measure.count)).aestronglyMeasurable.congr
    filter_upwards [hν] with h hh
    rw [integral_countable' (integrable_count_iff.mpr (ub hR hm e h hh j q).1)]
    simp [r]
  have fp : Measurable (fun h : Fin 4 → ℝ => -(4*e^2*w*(h j)^2/M)*boxKernel R (h j)) :=
    (by fun_prop : Measurable (fun h : Fin 4 → ℝ => -(4*e^2*w*(h j)^2/M))).mul
      ((boxKernel_measurable R).comp (measurable_pi_apply j))
  have meas : AEStronglyMeasurable (fun h => routedResponse R M w e h j q) ν := by
    simpa only [routedResponse,div_eq_mul_inv,r,Pi.add_apply,Pi.mul_apply] using
      fp.aestronglyMeasurable.add ((Complex.continuous_re.comp_aestronglyMeasurable sm).mul_const (((2*π*R)^4)⁻¹))
  apply (integrable_const (16*e^2*w/M*K+C*e^2/M^2)).mono' meas
  filter_upwards [hν] with h hh
  obtain ⟨hs,est⟩ := ub hR hm e h hh j q
  have rem := (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hs)) hv.le).trans est
  have contact : |-(4*e^2*w*(h j)^2/M)*boxKernel R (h j)| ≤ 16*e^2*w/M*K := by
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤4*e^2*w*(h j)^2/M)]
    apply mul_le_mul _ (uk hR (hh j)) (abs_nonneg _) (by positivity)
    have hs := pow_le_pow_left₀ (zero_le_one.trans (hh j).1) (hh j).2 2
    apply div_le_div_of_nonneg_right _ hm'.le
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0≤4*e^2*w by positivity)]
  rw [Real.norm_eq_abs]
  apply (abs_add_le ..).trans (add_le_add contact _)
  rw [abs_div,abs_of_pos hv]
  exact rem


/-- In the soft limit this uniform sign persists after common-length
averaging with normalized weights, which may themselves vary with the box,
and after the independent return-depth average of the harmonic transfer. -/
theorem averaged_routed_response_sign {w : ℝ} (hw : 0<w) :
    ∃ M₀ c : ℝ, 0<M₀ ∧ 0<c ∧ ∀ {M : ℝ}, M₀≤M → ∀ (e : ℝ)
      (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ L ∂μ, 0≤L) →
      ∀ {R p : ℕ → ℝ}, (∀ n, 1≤R n) → Tendsto p atTop (𝓝 0) →
      ∀ (j : Fin 4) (q : ℕ → Fin 4 → ℤ) (ν : ℕ → Measure (Fin 4 → ℝ)),
      (∀ n, IsProbabilityMeasure (ν n)) →
      (∀ n, ∀ᵐ h ∂ν n, ∀ i, h i∈Icc (1:ℝ) 2) →
      ∀ᶠ n in atTop,
        (∫ h, routedResponse (R n) M w e h j (q n) ∂ν n) *
          (∫ L, (wilsonBoundaryTransfer L ((p n)^2))^2 ∂μ) ≤ -(c*e^2/M) := by
  obtain ⟨M₀,c,mpos,cpos,bound⟩ := routed_response_sign hw
  refine ⟨max M₀ (8*(1+w)),c/2,mpos.trans_le (le_max_left ..),half_pos cpos,?_⟩
  intro M hM e μ hprob hμ R p hR hp j q ν hν hlen
  have half := (averaged_soft_transfer μ hμ hp).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  filter_upwards [half] with n hn
  letI := hν n
  have mBound := (le_max_left ..).trans hM
  have hi := routed_response_integrable (hR n) hw.le ((le_max_right ..).trans hM) e j (q n) (ν n) (hlen n)
  have av := integral_mono_ae hi (integrable_const (μ := ν n) (-(c*e^2/M)))
    ((hlen n).mono fun h hh => bound (hR n) mBound e h hh j (q n))
  have A : 0≤c*e^2/M := div_nonneg (mul_nonneg cpos.le (sq_nonneg e)) (mpos.trans_le mBound).le
  simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at av
  apply (mul_le_mul_of_nonneg_right av ((by norm_num : (0:ℝ)≤1/2).trans hn.le)).trans
  apply (mul_le_mul_of_nonpos_left hn.le (neg_nonpos.mpr A)).trans_eq
  ring


end UV.WilsonSoft
