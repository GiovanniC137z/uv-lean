import UV.PowerRadialLaw

/-! A scaled Laplace estimate in proper radius. The integration window in
the lower bound follows the minimizer as the return time tends to zero. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace UV.QuarticReturn

def returnDensity (u : ℝ→ℝ) (L : ℝ) :=
  (2*π*L)⁻¹ * ∫ r in Ioc (0:ℝ) 1, exp (-(r^2)/L)*u r^2

private def phase (q x : ℝ) := x^2+2*q/(3*x^3)

private theorem phase_min {a x : ℝ} (ha : 0<a) (hx : 0<x) :
    5*a^2/3 ≤ phase (a^5) x := by
  have p : 0≤(x-a)^2*(3*x^3+6*a*x^2+4*a^2*x+2*a^3) := by positivity
  dsimp only [phase]
  apply (le_of_mul_le_mul_right (a:=3*x^3) _ (by positivity))
  field_simp [hx.ne']; nlinarith only [p]

private theorem rescale_phase {t r : ℝ} (ht : 0<t) (hr : 0<r) (q : ℝ) :
    -(r^2)/t^5 + -(2*q)/(3*r^3) = -(phase q (r/t))/t^3 := by
  dsimp only [phase]; field_simp; ring

private def integrand (u : ℝ→ℝ) (t r : ℝ) := exp (-(r^2)/t^5)*u r^2
private def mass (u : ℝ→ℝ) (t : ℝ) := ∫ r in Ioc (0:ℝ) 1, integrand u t r

private theorem mass_integrable {u : ℝ→ℝ} (h : Continuous u) (t : ℝ) :
    IntegrableOn (integrand u t) (Ioc (0:ℝ) 1) :=
  (show Continuous (integrand u t) by unfold integrand; fun_prop).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem mass_upper {u : ℝ→ℝ} (hc : Continuous u) {t a B : ℝ} (ht : 0<t) (ha : 0<a)
    (bound : ∀ r∈Ioc (0:ℝ) 1, u r^2 ≤ B*exp (-(2*a^5)/(3*r^3))) :
    mass u t ≤ B*exp (-(5*a^2/3)/t^3) := by
  have estimate : ∀ r∈Ioc (0:ℝ) 1,integrand u t r ≤ B*exp (-(5*a^2/3)/t^3) := by
    intro r hr
    have NN : 0≤B := by
      have H := (sq_nonneg _).trans (bound r hr)
      exact (mul_nonneg_iff_of_pos_right (exp_pos _)).mp H
    calc integrand u t r ≤ exp (-(r^2)/t^5)*(B*exp (-(2*a^5)/(3*r^3))) :=
           mul_le_mul_of_nonneg_left (bound r hr) (exp_pos _).le
         _ = B*exp (-(phase (a^5) (r/t))/t^3) := by rw [←rescale_phase ht hr.1,exp_add]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (div_le_div_of_nonneg_right
           (neg_le_neg (phase_min ha (div_pos hr.1 ht))) (pow_pos ht 3).le)) NN
  calc mass u t ≤ ∫ _ : ℝ in Ioc (0:ℝ) 1, B*exp (-(5*a^2/3)/t^3) := by
         apply integral_mono_ae (mass_integrable hc t) (integrableOn_const (by simp))
         filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
         exact estimate r hr
       _ = _ := by simp

private theorem mass_lower {u : ℝ→ℝ} (hc : Continuous u) {a A s : ℝ}
    (ha : 0<a) (hA : 0<A) (hs : 0<s) (hh : ∀ r∈Ioc (0:ℝ) s, A*r^4*exp (-(2*a^5)/(3*r^3))≤u r^2)
    {ε : ℝ} (he : 0<ε) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      D*t^5*exp (-(5*a^2/3+ε)/t^3) ≤ mass u t := by
  have mi : phase (a^5) a=5*a^2/3 := by dsimp [phase]; field_simp; ring
  have cont : ContinuousAt (phase (a^5)) a := by unfold phase; fun_prop (disch := positivity)
  have ev : ∀ᶠ y in 𝓝[>] a, phase (a^5) y < 5*a^2/3+ε :=
    (cont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by rw [mi]; linarith)
  obtain ⟨z,hz,hwindow⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  have zpos : 0<z := ha.trans hz
  let D := (z-a)*A*a^4
  refine ⟨D,by dsimp [D]; exact mul_pos (mul_pos (sub_pos.mpr hz) hA) (pow_pos ha 4),?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hs zero_lt_one) zpos)] with t ht
  have tp := ht.1
  have tz : t*z < min s 1 := (lt_div_iff₀ zpos).mp ht.2
  have subwin : Ioc (t*a) (t*z) ⊆ Ioc (0:ℝ) 1 := fun r hr =>
    ⟨(mul_pos tp ha).trans hr.1,hr.2.trans (tz.le.trans (min_le_right ..))⟩
  let low := A*(t*a)^4*exp (-(5*a^2/3+ε)/t^3)
  have bound (r) (hr : r∈Ioc (t*a) (t*z)) : low ≤ integrand u t r := by
    have rp := (subwin hr).1
    have rm : r∈Ioc (0:ℝ) s := ⟨rp,hr.2.trans (tz.le.trans (min_le_left ..))⟩
    have mem : r/t∈Ioc a z :=
      ⟨(lt_div_iff₀ tp).mpr (by simpa only [mul_comm] using hr.1),
        (div_le_iff₀ tp).mpr (by simpa only [mul_comm] using hr.2)⟩
    have ph := hwindow mem
    change phase (a^5) (r/t)<5*a^2/3+ε at ph
    calc low ≤ A*r^4*exp (-(phase (a^5) (r/t))/t^3) :=
           mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos tp ha).le hr.1.le 4) hA.le)
             (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ph.le) (pow_pos tp 3).le))
             (exp_pos _).le (mul_nonneg hA.le (pow_nonneg rp.le _))
         _ = exp (-(r^2)/t^5)*(A*r^4*exp (-(2*a^5)/(3*r^3))) := by
           rw [←rescale_phase tp rp,exp_add]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hh _ rm) (exp_pos _).le
  have htaz : t*a≤t*z := mul_le_mul_of_nonneg_left hz.le tp.le
  calc D*t^5*exp (-(5*a^2/3+ε)/t^3) = ∫ _ : ℝ in Ioc (t*a) (t*z),low := by
         simp only [setIntegral_const,Real.volume_real_Ioc_of_le htaz,smul_eq_mul,D,low]; ring
       _ ≤ ∫ r in Ioc (t*a) (t*z),integrand u t r := by
         have ci : IntegrableOn (fun _ : ℝ => low) (Ioc (t*a) (t*z)) :=
           integrableOn_const (measure_Ioc_lt_top.ne) (by simp)
         have mi' : IntegrableOn (integrand u t) (Ioc (t*a) (t*z)) := (mass_integrable hc t).mono_set subwin
         exact setIntegral_mono_on ci mi' measurableSet_Ioc bound
       _ ≤ mass u t := setIntegral_mono_set (mass_integrable hc t)
          (ae_of_all _ fun r => mul_nonneg (exp_pos _).le (sq_nonneg _)) (Eventually.of_forall subwin)

private theorem log_prefactor (D : ℝ) (hD : 0<D) :
    Tendsto (fun t : ℝ => t^3*log (D*t^5)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have lp := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0<(3:ℝ))
  simp only [Real.rpow_ofNat] at lp
  have tp : Tendsto (fun t : ℝ => t^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).pow 3
  apply (show Tendsto (fun t : ℝ => t^3*log D+5*(log t*t^3)) (𝓝[>] (0:ℝ)) (𝓝 0) from by
    simpa using (tp.mul_const (log D)).add (lp.const_mul 5)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  rw [log_mul hD.ne' (pow_ne_zero 5 ht.ne'),log_pow]; ring

/-- Logarithmic return rate from the actual two-sided local density estimate.
The density is unrestricted away from the tip except for continuity. -/
theorem scaled_rate {u : ℝ→ℝ} (hc : Continuous u) {a : ℝ} (ha : 0<a)
    {A B s : ℝ} (hA : 0<A) (hB : 0<B) (hs : 0<s)
    (lo : ∀ r∈Ioc (0:ℝ) s, A*r^4*exp (-(2*a^5)/(3*r^3))≤u r^2)
    (hi : ∀ r∈Ioc (0:ℝ) 1, u r^2≤B*exp (-(2*a^5)/(3*r^3))) :
    Tendsto (fun t : ℝ => t^3*log ((2*π)⁻¹*mass u t)) (𝓝[>] (0:ℝ)) (𝓝 (-(5*a^2/3))) := by
  have posC : 0<(2*π)⁻¹ := by positivity
  have val (t : ℝ) (ht : 0<t) (D : ℝ) (hd : 0<D) (x : ℝ) :
      t^3*log (D*exp (-x/t^3))=t^3*log D-x := by
    rw [log_mul hd.ne' (exp_pos _).ne',log_exp]; field_simp; ring
  have lower (ε : ℝ) (he : 0<ε) := mass_lower hc ha hA hs lo he
  apply tendsto_order.mpr
  constructor
  · intro c h
    let ε := (-(5*a^2/3)-c)/2
    have he : 0<ε := half_pos (sub_pos.mpr h)
    obtain ⟨D,hd,H⟩ := lower ε he
    have m := (log_prefactor ((2*π)⁻¹*D) (mul_pos posC hd)).eventually_const_lt
      (show c+(5*a^2/3+ε)<0 by dsimp [ε]; linarith)
    filter_upwards [H,m,self_mem_nhdsWithin] with t hl htlim ht
    change 0<t at ht
    let K := (2*π)⁻¹*D*t^5
    have kp : 0<K := mul_pos (mul_pos posC hd) (pow_pos ht 5)
    have hL : K*exp (-(5*a^2/3+ε)/t^3)≤(2*π)⁻¹*mass u t := by
      simpa only [K,mul_assoc] using (mul_le_mul_of_nonneg_left hl posC.le)
    have hlog := mul_le_mul_of_nonneg_left (log_le_log (mul_pos kp (exp_pos _)) hL) (pow_pos ht 3).le
    rw [val t ht K kp] at hlog
    change c+(5*a^2/3+ε)<t^3*log K at htlim
    linarith
  · intro c h
    have lim : Tendsto (fun t : ℝ => t^3*log ((2*π)⁻¹*B)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (((tendsto_id (x:=𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) ).pow 3).mul_const (log ((2*π)⁻¹*B))
    obtain ⟨D,hd,H⟩ := lower 1 zero_lt_one
    filter_upwards [H,lim.eventually_lt_const (show 0<c+5*a^2/3 by linarith),self_mem_nhdsWithin] with t low cap ht
    change 0<t at ht
    have mp : 0<mass u t := (mul_pos (mul_pos hd (pow_pos ht _)) (exp_pos _)).trans_le low
    have hU := mul_le_mul_of_nonneg_left (mass_upper hc ht ha hi) posC.le
    rw [←mul_assoc] at hU
    have hlog := mul_le_mul_of_nonneg_left (log_le_log (mul_pos posC mp) hU) (pow_pos ht 3).le
    rw [val t ht _ (mul_pos posC hB)] at hlog
    change t^3*log ((2*π)⁻¹*B)<c+5*a^2/3 at cap
    linarith

end UV.QuarticReturn
