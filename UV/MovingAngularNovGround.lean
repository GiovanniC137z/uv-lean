import UV.MovingAngularNovEndpoints
import UV.ChargedRadialBasis

/-! Ground-state lower bounds for changing the radial endpoint measure.
At the regular boundary the lower bound follows by a classical barrier on
the half-collar, without assuming a derivative at the endpoint. -/
noncomputable section
open Real Set MeasureTheory Filter
open UV.CollarEigenmode
namespace UV.MovingChargedDepth

theorem ground_outer_lower {j E : ℝ} {u g : ℝ → ℝ}
    (H : NormalizedDirichletMode j E u g) (hp : ∀ r ∈ Ioo 0 1, 0<u r) :
    ∃ L : ℝ, 0<L ∧ ∀ r ∈ Icc (1/2 : ℝ) 1, L*(1-r) ≤ u r := by
  let M := 9+256*j^2
  have hm : 1 ≤ M := by dsimp [M]; nlinarith [sq_nonneg j]
  have hmpos : 0<M := zero_lt_one.trans_le hm
  let a := u (1/2)/(exp (M*(1/2))-1)
  have hd : 0 < exp (M*(1/2))-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have ha : 0<a := div_pos (hp _ ⟨by norm_num,by norm_num⟩) hd
  let f := fun s : ℝ => u (1-s)-a*(exp (M*s)-1)
  let f' := fun s : ℝ => -g (1-s)-a*(M*exp (M*s))
  have cfun : ContinuousOn f (Icc 0 (1/2)) :=
    (H.cont.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.2],by linarith [hs.1]⟩)).sub (by fun_prop)
  have deriv (s : ℝ) : HasDerivAt (fun x => exp (M*x)) (M*exp (M*s)) s := by
    convert (((hasDerivAt_id s).const_mul M).exp) using 1
    simp [mul_comm]
  have inside {s : ℝ} (hs : s ∈ Ioo 0 (1/2)) : 1-s ∈ Ioo 0 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have D1 (s : ℝ) (hs : s ∈ Ioo 0 (1/2)) : HasDerivAt f (f' s) s := by
    convert ((H.first _ (inside hs)).comp s ((hasDerivAt_id s).const_sub 1)).sub
      (((deriv s).sub_const 1).const_mul a) using 1
    simp [f']
  have ends : 0 ≤ f (1/2) := by
    have he : 1-(1/2:ℝ)=1/2 := by norm_num
    change 0 ≤ u (1-1/2)-(u (1/2)/(exp (M*(1/2))-1))*(exp (M*(1/2))-1)
    rw [he,div_mul_cancel₀ _ hd.ne',sub_self]
  have cap {s : ℝ} (hs : s ∈ Ioo 0 (1/2)) : potential j (1-s)-E ≤ M^2 := by
    have hr : (1/2:ℝ) ≤ 1-s := by linarith [hs.2]
    have hr' : 0<1-s := (inside hs).1
    have c2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hr 2
    have c8 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hr 8
    norm_num at c2 c8
    have q2 : 2/(1-s)^2 ≤ 8 := (div_le_iff₀ (pow_pos hr' _)).mpr (by linarith only [c2])
    have q8 : j^2/(1-s)^8 ≤ 256*j^2 := (div_le_iff₀ (pow_pos hr' _)).mpr (by
      nlinarith only [mul_nonneg (sq_nonneg j) (sub_nonneg.mpr c8)])
    have := H.energy_floor
    have hM : M≤M^2 := by nlinarith [sq_nonneg (M-1)]
    dsimp [potential]
    apply le_trans _ hM
    dsimp [M]
    linarith [sq_nonneg j]
  have nonneg := scalar_barrier_principle f f' cfun (by simp [f,H.one]) ends D1 (by
    intro s hs neg
    let p := potential j (1-s)-E
    have d2 : HasDerivAt f' (p*u (1-s)-a*M^2*exp (M*s)) s := by
      convert (((H.second _ (inside hs)).comp s ((hasDerivAt_id s).const_sub 1)).neg).sub
        (((deriv s).const_mul M).const_mul a) using 1
      dsimp [f',p,Function.comp_def]
      ring
    refine ⟨_,?_,d2⟩
    have h1 : p*u (1-s) ≤ M^2*u (1-s) := mul_le_mul_of_nonneg_right (cap hs) (hp _ (inside hs)).le
    have he : u (1-s) < a*(exp (M*s)-1) := sub_neg.mp neg
    nlinarith only [h1,mul_lt_mul_of_pos_left he (sq_pos_of_pos hmpos),mul_pos ha (sq_pos_of_pos hmpos)])
  refine ⟨a*M,mul_pos ha hmpos,?_⟩
  intro r hr
  have h := nonneg (1-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩
  simp only [f,sub_sub_cancel] at h
  have := Real.add_one_le_exp (M*(1-r))
  nlinarith only [h,mul_nonneg ha.le (sub_nonneg.mpr this)]
/-- A positive mode dominates an explicit tip barrier times the outer
Dirichlet distance. The bound is uniform on the entire interval. -/
theorem ground_collar_lower {q E : ℝ} (hq : 0<q) {u g : ℝ → ℝ}
    (H : NormalizedDirichletMode (3*q) E u g) (hp : ∀ r ∈ Ioo 0 1, 0<u r) :
    ∃ A : ℝ, 0<A ∧ ∀ r ∈ Ioc 0 1, A*barrier q r*(1-r) ≤ u r := by
  let b := u (1/2)/barrier q (1/2)
  have hpB := barrier_pos (c := q) (by norm_num : 0 < (1/2 : ℝ))
  have hb : 0<b := div_pos (hp _ ⟨by norm_num,by norm_num⟩) hpB
  have hE : 0<E := (by positivity : 0<2+(3*q)^2).trans H.energy_floor
  let f := fun r => u r-b*barrier q r
  let g' := fun r => g r-b*barrierD q r
  have td (r : ℝ) (hr : r ∈ Ioo 0 (1/2)) : HasDerivAt f (g' r) r :=
    (H.first r ⟨hr.1,by linarith [hr.2]⟩).sub ((barrier_gradient q hr.1).const_mul b)
  have tip := scalar_barrier_principle (h := 1/2) f g'
    ((H.cont.mono (Icc_subset_Icc_right (by norm_num))).sub
      (continuousOn_const.mul (barrier_continuous hq))) (by simp [f,H.zero,barrier])
    (show 0 ≤ u (1/2)-b*barrier q (1/2) by dsimp [b]; rw [div_mul_cancel₀ _ hpB.ne',sub_self])
    td (by
      intro r hr hn
      have hri : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
      refine ⟨_,?_,(H.second r hri).sub ((barrier_laplacian q hr.1).const_mul b)⟩
      have pv : 0 ≤ potential (3*q) r := by dsimp [potential]; positivity
      change u r-b*barrier q r<0 at hn
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos pv hn.le,mul_pos hE (hp _ hri)])
  obtain ⟨L,hL,hLr⟩ := ground_outer_lower H hp
  refine ⟨min b L,lt_min hb hL,?_⟩
  intro r hr
  have pB := (barrier_pos (c := q) hr.1).le
  by_cases hsmall : r ≤ 1/2
  · apply le_trans _ (sub_nonneg.mp (tip r ⟨hr.1.le,hsmall⟩))
    apply (mul_le_of_le_one_right (mul_nonneg (le_min hb.le hL.le) pB) (by linarith [hr.1])).trans
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) pB
  · apply le_trans _ (hLr r ⟨(not_le.mp hsmall).le,hr.2⟩)
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr.2)
    apply (mul_le_of_le_one_right (le_min hb.le hL.le) ?_).trans (min_le_right _ _)
    have hpow : r^2 ≤ 1 := (pow_le_one₀ hr.1.le hr.2)
    exact (mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (pow_nonneg hr.1.le _)))).trans hpow

/-- At Agmon rate q/2 the fifth-half power of the heat envelope absorbs
the inverse square root of the ground mode, both at the singular tip and
at the regular Dirichlet boundary. -/
theorem ground_heat_endpoint_integrable {q E : ℝ} (hq : 0<q) {u g : ℝ → ℝ}
    (H : NormalizedDirichletMode (3*q) E u g) (hp : ∀ r ∈ Ioo 0 1, 0<u r) :
    IntegrableOn (fun r : ℝ => exp (-(5*q/4)/r^3)*(u r)^(-(1/2) : ℝ)) (Ioc 0 1) := by
  obtain ⟨A,hA,hl⟩ := ground_collar_lower hq H hp
  let D := 3*q/4
  have hd : 0<D := by dsimp [D]; positivity
  let m := volume.restrict (Ioc (0:ℝ) 1)
  have hm : AEMeasurable u m :=
    ((H.cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  have hi : Integrable (fun r : ℝ => (1-r)^(-(1/2) : ℝ)) m := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (by norm_num : -1 < (-(1/2) : ℝ))).comp_sub_left 1
    simpa [m] using h.1
  have bound (r : ℝ) (hr : r ∈ Ioo 0 1) : exp (-(5*q/4)/r^3)*(u r)^(-(1/2) : ℝ) ≤
      (A^(-(1/2) : ℝ)*D⁻¹)*(1-r)^(-(1/2) : ℝ) := by
    have h1 := sub_pos.mpr hr.2
    have he := Real.rpow_le_rpow_of_nonpos (mul_pos (mul_pos hA (barrier_pos hr.1)) h1)
      (hl r ⟨hr.1,hr.2.le⟩) (by norm_num : (-(1/2) : ℝ) ≤ 0)
    have hinv : (r^2)^(-(1/2) : ℝ) = r⁻¹ := by
      rw [← Real.rpow_natCast_mul hr.1.le]
      norm_num [Real.rpow_neg_one]
    have hcost : r⁻¹*exp (-D/r^3) ≤ D⁻¹ := by
      have h0 : 0 < D/r^3 := div_pos hd (pow_pos hr.1 _)
      have h2 : r^2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      rw [neg_div,Real.exp_neg]
      apply (mul_le_mul_of_nonneg_left (inv_anti₀ h0 (le_trans (by linarith : D/r^3 ≤ D/r^3+1)
        (Real.add_one_le_exp _))) (inv_nonneg.mpr hr.1.le)).trans
      rw [inv_div]
      calc r⁻¹*(r^3/D) = r^2/D := by field_simp
           _ ≤ D⁻¹ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hd.le)
    apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
    rw [Real.mul_rpow (mul_nonneg hA.le (barrier_pos (c := q) hr.1).le) h1.le,
      Real.mul_rpow hA.le (barrier_pos (c := q) hr.1).le,barrier,
      Real.mul_rpow (sq_nonneg _) (exp_pos _).le,hinv,← Real.exp_mul]
    calc _ = (A^(-(1/2) : ℝ)*(r⁻¹*exp (-D/r^3)))*(1-r)^(-(1/2) : ℝ) := by
           rw [show -D/r^3= -(5*q/4)/r^3+(-q/r^3)*(-(1/2)) by dsimp [D]; ring,Real.exp_add]
           ring
         _ ≤ _ := by gcongr
  apply (hi.const_mul (A^(-(1/2) : ℝ)*D⁻¹)).mono'
    ((by fun_prop : Measurable (fun r : ℝ => exp (-(5*q/4)/r^3))).aestronglyMeasurable.mul
      (hm.pow_const _).aestronglyMeasurable)
  have hh : ∀ᵐ r ∂m, r ∈ Ioo (0:ℝ) 1 := by
    change ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1), _
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hh] with r hr
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (hp _ hr).le _))]
  exact bound r hr

end UV.MovingChargedDepth
