import UV.ShellHeatStep

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

theorem split_ratio (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (1-gain n)*r^(-N n) < 1 := by
  have h : ContinuousAt (fun r : ℝ => (1-gain n)*r^(-N n)) 1 := by fun_prop (disch := simp)
  have h1 : (1-gain n)*(1:ℝ)^(-N n) < 1 := by simpa using gain_pos n
  have he := (h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).eventually
    (gt_mem_nhds h1)
  obtain ⟨r,hr,hr',hb⟩ := ((show ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r from (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
    (Eventually.and self_mem_nhdsWithin he)).exists
  exact ⟨r,hr,hr',hb⟩

theorem Neumann.shift_bound (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ a > 0, ∀ x ∈ B n, ∀ y ∈ B n,
      K.p (t+a) x y ≤ C*t^(-N n) := by
  obtain ⟨r,hr,hr',hκ⟩ := split_ratio n
  let κ := (1-gain n)*r^(-N n)
  let D := floorC n*(1-r)^(-N n)
  have hd : 0 < 1-κ := sub_pos.mpr hκ
  have hn' : 0 < N n := by unfold N; positivity
  have hd' : 0 < D := mul_pos (floor_pos _) (Real.rpow_pos_of_pos (sub_pos.mpr hr') _)
  refine ⟨D/(1-κ),by positivity,?_⟩
  intro t ht a ha x hx y hy
  let f (z : ℝ × V n) := z.1^(N n) * K.p (z.1+a) z.2 y
  let S := Icc 0 t ×ˢ B n
  have hf : ContinuousOn f S := by
    apply ContinuousOn.mul (continuous_fst.rpow_const (fun _ => Or.inr hn'.le)).continuousOn
    exact K.cont.comp (f:=fun z : ℝ × V n => (z.1+a,z.2,y)) (by fun_prop)
      (fun z hz => ⟨show 0 < z.1+a from add_pos_of_nonneg_of_pos hz.1.1 ha,mem_univ _⟩)
  obtain ⟨⟨u,z⟩,⟨hu,hz⟩,hmax⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn
    (show S.Nonempty from ⟨(t,x),right_mem_Icc.mpr ht.1.le,hx⟩) hf
  change u ∈ Icc 0 t at hu
  let M := f (u,z)
  have bound (v) (hv : v ∈ Ioc (0:ℝ) t) (w) (hw : w ∈ B n) :
      K.p (v+a) w y ≤ M * v^(-N n) := by
    rw [rpow_neg hv.1.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hv.1 _),mul_comm]
    exact hmax (show (v,w) ∈ S from ⟨⟨hv.1.le,hv.2⟩,hw⟩)
  have hM : 0 ≤ M := mul_nonneg (rpow_nonneg hu.1 _)
    (K.pos _ (add_pos_of_nonneg_of_pos hu.1 ha) _ _)
  refine (bound t ⟨ht.1,le_rfl⟩ x hx).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg ht.1.le _))
  rcases hu.1.eq_or_lt with he|hp
  · change u ^ N n * K.p (u+a) z y ≤ _
    rw [← he, zero_rpow hn'.ne', zero_mul]
    positivity
  have hs : 0 < (1-r)*u := mul_pos (sub_pos.mpr hr') hp
  have hs' : (1-r)*u ≤ 1 :=
    (mul_le_of_le_one_left hp.le (by linarith)).trans (hu.2.trans ht.2)
  have hr0 : 0 < r*u := mul_pos hr hp
  have hrt : r*u ≤ t := (mul_le_of_le_one_left hp.le hr'.le).trans hu.2
  have hb := K.step hz hy hs hs' (add_pos hr0 ha)
    (mul_nonneg hM (rpow_nonneg hr0.le _)) (bound _ ⟨hr0,hrt⟩)
  rw [show (1-r)*u+(r*u+a)=u+a by ring,mul_rpow (sub_nonneg.mpr hr'.le) hp.le,
    mul_rpow hr.le hp.le] at hb
  have he : M ≤ D + κ*M := by
    calc
      M ≤ _ := mul_le_mul_of_nonneg_left hb (rpow_nonneg hp.le (N n))
      _ = D+κ*M := by
        unfold D κ
        rw [Real.rpow_neg hp.le]
        field_simp
  rw [le_div_iff₀ hd]
  linarith

theorem Neumann.upper (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x ∈ B n, ∀ y ∈ B n,
      K.p t x y ≤ C*(1+t^(-N n)) := by
  obtain ⟨D,hD,bd⟩ := K.shift_bound hn
  refine ⟨D*(1/2:ℝ)^(-N n),by positivity,?_⟩
  intro t ht x hx y hy
  rcases le_total t 1 with h|h
  · have hb := bd _ ⟨half_pos ht,by linarith⟩ _ (half_pos ht) x hx y hy
    rw [add_halves,div_eq_mul_one_div t,mul_rpow ht.le (by norm_num : (0:ℝ)≤1/2),
      mul_comm (t^(-N n)),←mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have hb := bd (1/2) (by constructor <;> norm_num) (t-1/2) (by linarith) x hx y hy
    rw [add_sub_cancel] at hb
    exact hb.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

end UV.ShellHeat
