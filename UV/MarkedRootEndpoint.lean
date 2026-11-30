import UV.MarkedRootVacuum
import UV.HeatLinkDepthThreshold

/-! Exact radial criterion for the marked root vacuum once its free log
has the Weyl term plus a uniformly bounded proper-time remainder. -/

noncomputable section
open MeasureTheory Real Set Filter UV.HeatLinkGround
open scoped Topology
namespace UV.MarkedRoot

private theorem at_tip {p : ℝ} (hp : 0<p) :
    Tendsto (fun r : ℝ => r^p) (𝓝[>] 0) (𝓝 0) := by
  simpa [zero_rpow hp.ne'] using (continuous_rpow_const hp.le).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)

private def logModel (p A B n r : ℝ) := n*log r+B*r^(-(6:ℝ))-A*r^(-p)

private theorem scaled {p s : ℝ} (hs : 0<s) (h₆ : 6≤s) (hp : p≤s) (A B n : ℝ) :
    Tendsto (fun r : ℝ => logModel p A B n r*r^s) (𝓝[>] 0)
      (𝓝 ((if s=6 then B else 0)-(if p=s then A else 0))) := by
  have pow (q : ℝ) (hq : q≤s) : Tendsto (fun r : ℝ => r^(s-q)) (𝓝[>] 0) (𝓝 (if q=s then 1 else 0)) := by
    by_cases he : q=s
    · simp [he]
    · simpa [he] using at_tip (sub_pos.mpr (lt_of_le_of_ne hq he))
  have h := (((tendsto_log_mul_rpow_nhdsGT_zero hs).const_mul n).add ((pow 6 h₆).const_mul B)).sub ((pow p hp).const_mul A)
  simp only [mul_zero,zero_add,mul_ite,mul_one] at h
  simp only [eq_comm (a := s) (b := 6)]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : r∈Ioi 0)
  dsimp only [logModel,Pi.sub_apply,Pi.add_apply]
  rw [sub_mul,add_mul,mul_assoc,mul_assoc,mul_assoc,←rpow_add hr,←rpow_add hr]
  rw [show -6+s=s-6 by ring,show -p+s=s-p by ring]

def weighted (W u : ℝ → ℝ) (N r : ℝ) := u r^2*exp (W r-N*log r)

/-- For any real inverse-power mark N the matched endpoint has the
sharp condition N<d+1. Strict radial suppression absorbs every fixed N.
If the positive vacuum exponent wins, even the unmarked normalization
diverges. -/
theorem radial_criterion {d q E B C : ℝ} (hd : 1<d) (hq : 0<q) (hB : 0<B)
    (u g W : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r∈Ioo 0 1, 0<u r)
    (h₁ : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r)
    (h₂ : ∀ r∈Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (hw : Measurable W) (hbound : ∀ r, 0<r → |W r-B*r^(-(6:ℝ))|≤C) (N : ℝ) :
    let p := d-1
    let A := 2*q/p
    IntegrableOn (weighted W u N) (Ioc 0 1) ↔
      6<p ∨ (p=6 ∧ (B<A ∨ (A=B ∧ N<d+1))) := by
  intro p A
  have hpp : 0<p := sub_pos.mpr hd
  have hA : 0<A := div_pos (by positivity) hpp
  let s := max p 6
  have hs : 0<s := hpp.trans_le (le_max_left ..)
  let z := (if s=6 then B else 0)-(if p=s then A else 0)
  have Z (n) := scaled (p := p) hs (le_max_right ..) (le_max_left ..) A B n
  change ∀ n, Tendsto (fun r => logModel p A B n r*r^s) (𝓝[>] 0) (𝓝 z) at Z
  have signs : (z<0 ↔ 6<p ∨ (p=6 ∧ B<A)) ∧ (z=0 ↔ p=6 ∧ A=B) := by
    rcases lt_trichotomy p 6 with h|h|h
    · simp [z,s,max_eq_right h.le,h.ne,not_lt.mpr h.le,hB.ne',hB.le]
    · simp [z,s,h,sub_neg,eq_comm]; constructor <;> intro h <;> linarith
    · simp [z,s,max_eq_left h.le,h.ne',h,neg_lt_zero.mpr hA,hA.ne']
  have hm : AEStronglyMeasurable (weighted W u N) (volume.restrict (Ioc 0 1)) :=
    (((hu.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      (continuous_exp.measurable.comp (hw.sub (measurable_const.mul measurable_log))).aestronglyMeasurable
  have fn (r) : 0≤weighted W u N r := mul_nonneg (sq_nonneg _) (exp_pos _).le
  obtain ⟨l,v,hl,hv,H⟩ := angular_ground_density hd hq u g hu hz hp h₁ h₂
  have compare (k : ℝ) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      (l*exp (-C))*r^k*exp (logModel p A B (d-N-k) r) ≤ weighted W u N r ∧
      weighted W u N r ≤ (v*exp C)*r^k*exp (logModel p A B (d-N-k) r) := by
    filter_upwards [H,self_mem_nhdsWithin] with r h (hr : r∈Ioi 0)
    have e (L c : ℝ) : (L*exp c)*r^k*exp (logModel p A B (d-N-k) r) =
        L*(r^d*exp (-A*r^(-p)))*exp (c+B*r^(-(6:ℝ))-N*log r) := by
      rw [rpow_def_of_pos hr,rpow_def_of_pos hr]; unfold logModel
      simp only [mul_assoc,←exp_add]; congr 2; ring
    rw [e,e]
    have hb := abs_le.mp (hbound r hr)
    refine ⟨mul_le_mul h.1 (exp_le_exp.mpr (by linarith only [hb.1])) (exp_pos _).le (sq_nonneg _),
      mul_le_mul h.2 (exp_le_exp.mpr (by linarith only [hb.2])) (exp_pos _).le (mul_nonneg hv.le (mul_nonneg (rpow_nonneg hr.le _) (exp_pos _).le))⟩
  have patch {k K : ℝ} (hk : -1<k) (HB : ∀ᶠ r in 𝓝[>] (0:ℝ), weighted W u N r≤K*r^k) :
      IntegrableOn (weighted W u N) (Ioc 0 1) := by
    obtain ⟨δ,hδ,Hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp HB
    let a := min δ 1
    have ha : 0<a := lt_min hδ zero_lt_one
    have ha₁ : a≤1 := min_le_right ..
    have Hk : IntegrableOn (fun r : ℝ => r^k) (Ioc 0 a) := by rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact (intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr hk
    have hi : IntegrableOn (weighted W u N) (Ioc 0 a) := (Hk.const_mul K).mono'
      (hm.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ha₁) le_rfl))
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => (Real.norm_of_nonneg (fn r)).le.trans (Hδ ⟨hr.1,hr.2.trans (min_le_left ..)⟩))
    let G := fun r : ℝ => u r^2*exp (B*r^(-(6:ℝ))+C-N*log r)
    have hg : ContinuousOn G (Icc a 1) := by
      apply ((hu.mono (Icc_subset_Icc_left ha.le)).pow 2).mul
      intro r hr
      exact (by fun_prop (disch := first | exact (ha.trans_le hr.1).ne' | positivity) : ContinuousAt (fun x : ℝ => exp (B*x^(-(6:ℝ))+C-N*log x)) r).continuousWithinAt
    have hbig : IntegrableOn (weighted W u N) (Ioc a 1) := by
      apply (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' (hm.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left ha.le) le_rfl))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (fn r)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [(abs_le.mp (hbound r (ha.trans hr.1))).2])) (sq_nonneg _)
    apply (hi.union hbig).mono_set
    intro r hr
    by_cases h : r≤a
    · exact Or.inl ⟨hr.1,h⟩
    · exact Or.inr ⟨lt_of_not_ge h,hr.2⟩
  have necessary {k K : ℝ} (hK : 0<K) (HB : ∀ᶠ r in 𝓝[>] (0:ℝ), K*r^k≤weighted W u N r)
      (hi : IntegrableOn (weighted W u N) (Ioc 0 1)) : -1<k := by
    obtain ⟨δ,hδ,Hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp HB
    let a := min δ 1
    have ha : 0<a := lt_min hδ zero_lt_one
    have hj := (hi.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (min_le_right δ 1)))).const_mul K⁻¹
    apply (intervalIntegral.integrableOn_Ioo_rpow_iff ha).mp
    apply hj.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (rpow_nonneg hr.1.le _)]
    exact (le_div_iff₀ hK).mpr (by simpa only [mul_comm K] using Hδ ⟨hr.1,hr.2.le.trans (min_le_left ..)⟩) |>.trans_eq (by ring)
  rcases lt_trichotomy z 0 with h|h|h
  · have hi := patch (k := 0) (by norm_num) (K := v*exp C) (by
      filter_upwards [compare 0,(Z (d-N-0)).eventually_le_const h,self_mem_nhdsWithin] with r H h' (hr : r∈Ioi 0)
      exact H.2.trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (nonpos_of_mul_nonpos_left h' (rpow_pos_of_pos hr _)))))
    exact iff_of_true hi (by rcases signs.1.mp h with h|⟨h,h'⟩; exact Or.inl h; exact Or.inr ⟨h,Or.inl h'⟩)
  · obtain ⟨ep,eA⟩ := signs.2.mp h
    have hm₀ (r : ℝ) : logModel p A B (d-N-(d-N)) r=0 := by unfold logModel; rw [ep,eA]; ring
    have hc := compare (d-N)
    simp only [hm₀,exp_zero,mul_one] at hc
    have he : IntegrableOn (weighted W u N) (Ioc 0 1) ↔ -1<d-N :=
      ⟨necessary (mul_pos hl (exp_pos _)) (hc.mono fun _ H => H.1), fun H => patch H (hc.mono fun _ H => H.2)⟩
    rw [he,ep,eA]; simp; constructor <;> intro h <;> linarith
  · have hno : ¬ IntegrableOn (weighted W u N) (Ioc 0 1) := by
      intro hi
      apply (lt_irrefl (-1:ℝ))
      apply necessary (k := -1) (K := l*exp (-C)) (mul_pos hl (exp_pos _)) _ hi
      filter_upwards [compare (-1),(Z (d-N- -1)).eventually_const_le h,self_mem_nhdsWithin] with r H h' (hr : r∈Ioi 0)
      exact (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hl.le (exp_pos _).le) (rpow_nonneg hr.le _)) (one_le_exp (nonneg_of_mul_nonneg_left h' (rpow_pos_of_pos hr _)))).trans H.1
    refine iff_of_false hno ?_
    rintro (h₁|⟨h₁,h₂|⟨h₂,_⟩⟩)
    · exact (not_lt_of_ge h.le) (signs.1.mpr (Or.inl h₁))
    · exact (not_lt_of_ge h.le) (signs.1.mpr (Or.inr ⟨h₁,h₂⟩))
    · exact h.ne' (signs.2.mpr ⟨h₁,h₂⟩)

/-- Radial classification for the proper-time free log of a heat trace
with integrable Weyl remainder. The coefficient is fixed by the volume. -/
theorem marked_vacuum_threshold {H : ℝ → ℝ} {V d q E : ℝ} (hV : 0<V)
    (mH : Measurable H) (hR : IntegrableOn (remainder (3*V/(16*π^2)) H) (Ioi 0))
    (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hz : u 0=0)
    (hp : ∀ r∈Ioo 0 1, 0<u r) (h₁ : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r)
    (h₂ : ∀ r∈Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r) (N : ℝ) :
    let p := d-1
    let A := 2*q/p
    let B := 3*V/(16*π^3)
    IntegrableOn (weighted (freeLog H) u N) (Ioc 0 1) ↔
      6<p ∨ (p=6 ∧ (B<A ∨ (A=B ∧ N<d+1))) := by
  obtain ⟨C,_,hc⟩ := free_log_estimate hR
  have hm : Measurable (fun z : ℝ × ℝ => exp (-z.1^2/z.2)*H z.2/z.2^2) := by fun_prop
  have hw : Measurable (freeLog H) := measurable_const.mul
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))).measurable
  apply radial_criterion hd hq (by positivity) u g (freeLog H) hu hz hp h₁ h₂ hw (C := C) _ N
  intro r hr
  simpa only [rpow_neg hr.le,rpow_ofNat,div_eq_mul_inv] using hc r hr

end UV.MarkedRoot
