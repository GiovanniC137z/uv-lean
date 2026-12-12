import UV.ParityFinishEquality

/-! The one-flavor mixed-parity example. Although both residues are
positive, the numerator has a lower-mass zero. -/
noncomputable section
open Set Matrix MeasureTheory Filter Real
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

def mixed (m : ℝ) (z : ℂ) := (3/4:ℂ)*(z+m)⁻¹ + (1/4:ℂ)*(z-m)⁻¹

theorem mixed_quotient (m : ℝ) (z : ℂ) (hp : z+m ≠ 0) (hn : z-m ≠ 0) :
    mixed m z = (z-m/2)/(z^2-(m:ℂ)^2) := by
  rw [mixed,sq_sub_sq]
  field_simp
  ring

theorem mixed_negative (m : ℝ) {z : ℂ} (hz : 0 < z.im) : (mixed m z).im < 0 := by
  have h₁ : z+m ≠ 0 := fun e => by
    have he := congrArg Complex.im e
    simp at he
    linarith
  have h₂ : z-m ≠ 0 := fun e => by
    have he := congrArg Complex.im e
    simp at he
    linarith
  have hn (w : ℂ) (hw : w ≠ 0) (hi : 0 < w.im) : (w⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hw)
  have hp := hn _ h₁ (by simpa)
  have hm := hn _ h₂ (by simpa)
  rw [mixed]
  simp [Complex.mul_im] at hp hm ⊢
  linarith

theorem mixed_continuous (m : ℝ) {z : ℂ} (hp : z+m ≠ 0) (hn : z-m ≠ 0) :
    ContinuousAt (mixed m) z := by unfold mixed; fun_prop (disch := assumption)

def exampleCov (m : ℝ) : Covariance 1 where
  G z := !![mixed m z]
  upper := by
    intro z hz
    have hp : z+m ≠ 0 := fun e => by
      have he := congrArg Complex.im e
      simp at he
      exact (show 0 < z.im from hz).ne he.symm
    have hn : z-m ≠ 0 := fun e => by
      have he := congrArg Complex.im e
      simp at he
      exact (show 0 < z.im from hz).ne he.symm
    apply ContinuousAt.continuousWithinAt
    exact (show Continuous (fun z : ℂ => !![z]) by
      apply continuous_matrix; intro i j; fin_cases i; fin_cases j; exact continuous_id).continuousAt.comp
        (mixed_continuous m hp hn)
  sign := by
    intro z hz v hv
    have hn : v 0 ≠ 0 := by
      intro h
      apply hv
      ext i
      fin_cases i
      exact h
    have he : star v ⬝ᵥ ((!![mixed m z] : Mat 1) *ᵥ v) =
        (Complex.normSq (v 0) : ℂ) * mixed m z := by
      simp only [dotProduct,mulVec,Fin.sum_univ_one,Pi.star_apply]
      change star (v 0) * (mixed m z * v 0) = _
      rw [Complex.star_def,mul_comm (mixed m z),←mul_assoc,mul_comm (conj (v 0)),Complex.mul_conj]
    rw [he,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hn) (mixed_negative _ hz)
  reflect := by
    intro z _
    ext i j
    fin_cases i
    fin_cases j
    simp [mixed]

theorem single_trace (z : ℂ) : (traceLog (!![z] : Mat 1)).im = z.arg := by
  let f := fun _ : Fin 1 => z
  have he : roots f = (!![z] : Mat 1).charpoly.roots := by
    apply (det_eq_iff _ _).mp
    intro w
    simp [f,Matrix.scalar]
  rw [trace_list _ he,Fin.sum_univ_one]

theorem arg_limit {y : ℝ → ℂ} {a : ℝ} (ha : a ≠ 0)
    (h : Tendsto y (𝓝[>] 0) (𝓝 (a:ℂ)))
    {s : ℝ} (hside : ∀ t > 0, (y t).arg = s * Real.arccos ((y t).re / ‖y t‖)) :
    Tendsto (fun t => (y t).arg) (𝓝[>] 0) (𝓝 (s * (if a < 0 then π else 0))) := by
  have hn : ‖(a:ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr ha)
  have ht := (tendsto_const_nhds (x:=s)).mul (Real.continuous_arccos.continuousAt.tendsto.comp
    ((Complex.continuous_re.continuousAt.tendsto.comp h).div h.norm hn))
  have he : Real.arccos ((a:ℂ).re/‖(a:ℂ)‖) = (if a < 0 then π else 0) := by
    rw [Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
    rcases ha.lt_or_gt with h|h
    · rw [abs_of_neg h,div_neg_eq_neg_div,div_self ha,Real.arccos_neg_one,if_pos h]
    · rw [abs_of_pos h,div_self ha,Real.arccos_one,if_neg h.not_gt]
  change Tendsto _ _ (𝓝 (s * Real.arccos ((a:ℂ).re/‖(a:ℂ)‖))) at ht
  rw [he] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (hside t ht).symm


theorem root_at_zero {v : ℝ} (hv : 0 < v) :
    Tendsto (root v) (𝓝[>] 0) (𝓝 (√v:ℂ)) := by
  have he (y) : root v y = (rootReal v y:ℂ) - (rootReal (-v) y:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [root]
  have hc : Continuous (root v) := by
    simp_rw [show root v = fun y => (rootReal v y:ℂ) - (rootReal (-v) y:ℂ)*Complex.I from funext he]
    unfold rootReal
    fun_prop
  have h₀ : root v 0 = (√v:ℂ) := by
    rw [he]
    simp [rootReal,sqrt_sq_eq_abs,abs_of_pos hv,add_self_div_two]
  rw [←h₀]
  exact hc.continuousAt.continuousWithinAt

def realMixed (m x : ℝ) := (x-m/2)/(x^2-m^2)

theorem mixed_limit {x m : ℝ} {w : ℝ → ℂ} (hn : x^2 ≠ m^2)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 (x:ℂ))) :
    Tendsto (fun y => mixed m (w y)) (𝓝[>] 0) (𝓝 (realMixed m x:ℂ)) := by
  have hp : (x:ℂ)+m ≠ 0 := by exact_mod_cast (show x+m ≠ 0 by
    intro h; apply hn; rw [eq_neg_of_add_eq_zero_left h,neg_sq])
  have hq : (x:ℂ)-m ≠ 0 := by exact_mod_cast (show x-m ≠ 0 by
    intro h; apply hn; rw [sub_eq_zero.mp h])
  have he : (realMixed m x:ℂ) = mixed m x := by
    rw [mixed_quotient _ _ hp hq]
    unfold realMixed
    push_cast
    rfl
  rw [he]
  exact (mixed_continuous m hp hq).tendsto.comp hw

theorem mix_phase {v m : ℝ} (hm : 0 < m) (hv : 0 < v)
    (hn : v ≠ m^2) (hl : v ≠ (m/2)^2) :
    (exampleCov m).phase v = 2*step m v-step (m/2) v := by
  let x := √v
  have hx : 0 < x := sqrt_pos_of_pos hv
  have hs : x^2 = v := sq_sqrt hv.le
  have hn' : x^2 ≠ m^2 := hs ▸ hn
  have hp : x-m/2 ≠ 0 := by
    intro h
    exact hl (hs.symm.trans (congrArg (fun y : ℝ => y^2) (sub_eq_zero.mp h)))
  have hu : realMixed m x ≠ 0 := div_ne_zero hp (sub_ne_zero.mpr hn')
  have hd : realMixed m (-x) ≠ 0 := div_ne_zero (by linarith) (by rw [neg_sq];exact sub_ne_zero.mpr hn')
  have h₁ := mixed_limit hn' (root_at_zero hv)
  have h₂ := mixed_limit (show (-x)^2 ≠ m^2 by simpa only [neg_sq] using hn')
    (show Tendsto (fun y => -root v y) (𝓝[>] 0) (𝓝 ((-x:ℝ):ℂ)) by
      simpa only [Complex.ofReal_neg] using (root_at_zero hv).neg)
  have ha := arg_limit hu h₁ (s:=1) (fun y hy => by
    have he : mixed m (root v y) = conj (mixed m (conj (root v y))) := by
      have hc := (exampleCov m).reflect (conj (root v y)) (neg_pos.mpr (root_quadrant v hy).2)
      rw [starRingEnd_self_apply] at hc
      exact congrArg (fun A : Mat 1 => A 0 0) hc
    have him : 0 < (mixed m (root v y)).im := by
      rw [he,Complex.conj_im]
      exact neg_pos.mpr (mixed_negative m (neg_pos.mpr (root_quadrant v hy).2))
    rw [Complex.arg_of_im_pos him,one_mul])
  have hb := arg_limit hd h₂ (s:= -1) (fun y hy => by
    rw [Complex.arg_of_im_neg (mixed_negative m (neg_pos.mpr (root_quadrant v hy).2)),neg_one_mul])
  let a := (if realMixed m x < 0 then π else 0)
  let b := (if realMixed m (-x) < 0 then π else 0)
  have he : (b-a)/π = 2*step m v-step (m/2) v := by
    unfold a b realMixed step
    rw [neg_sq,hs]
    rcases lt_or_gt_of_ne hn with hl₁|hl₁
    · rw [if_neg hl₁.not_gt,if_neg (not_lt.mpr (div_nonneg_of_nonpos
        (by linarith : -x-m/2 ≤ 0) (sub_nonpos.mpr hl₁.le)))]
      rcases lt_or_gt_of_ne hl with hl₂|hl₂
      · have hx' : x < m/2 := (sq_lt_sq₀ hx.le (by positivity)).mp (by linarith)
        rw [if_neg hl₂.not_gt,if_neg (not_lt.mpr (div_nonneg_of_nonpos
          (sub_nonpos.mpr hx'.le) (sub_nonpos.mpr hl₁.le)))]
        simp
      · have hx' : m/2 < x := (sq_lt_sq₀ (by positivity) hx.le).mp (by linarith)
        rw [if_pos hl₂,if_pos (div_neg_of_pos_of_neg (sub_pos.mpr hx') (sub_neg.mpr hl₁))]
        field_simp
        ring
    · have hx' : m/2 < x := (sq_lt_sq₀ (by positivity) hx.le).mp (by nlinarith)
      rw [if_pos hl₁,if_pos (show (m/2)^2 < v by nlinarith),
        if_pos (div_neg_of_neg_of_pos (by linarith : -x-m/2 < 0) (sub_pos.mpr hl₁)),
        if_neg (not_lt.mpr (div_nonneg (sub_nonneg.mpr hx'.le) (sub_nonneg.mpr hl₁.le)))]
      field_simp
      ring
  rw [←he]
  apply Covariance.phase_at
  have ht := (((ha.add hb).neg).div_const π)
  rw [one_mul,neg_one_mul,neg_add_rev,neg_neg,←sub_eq_add_neg] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro y
  simp [Covariance.interior,Covariance.psi,exampleCov,single_trace]
  ring


theorem feynman_avoid {S : ℝ} (hs : 0 < S) (a : ℝ) :
    ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1), parityFeynman u * S ≠ a := by
  apply ae_restrict_of_ae
  by_cases h : ∃ u : ℝ, parityFeynman u*S=a
  · obtain ⟨x,hx⟩ := h
    have hu (t : ℝ) : ∀ᵐ u ∂volume, u ≠ t := by rw [ae_iff];simp
    filter_upwards [hu x,hu (1-x)] with u h₁ h₂
    intro he
    have h₃ : parityFeynman u = parityFeynman x := mul_right_cancel₀ hs.ne' (he.trans hx.symm)
    have hp : (u-x)*(u-(1-x)) = 0 := by unfold parityFeynman at h₃; linarith
    exact (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)) hp
  · exact ae_of_all _ (fun u h' => h ⟨u,h'⟩)

theorem mix_cut {S m : ℝ} (hm : 0 < m) (hs : 0 < S) :
    parityPhaseCut (exampleCov m).phase S =
      2*parityPhaseCut (step m) S-parityPhaseCut (step (m/2)) S := by
  rw [←cut_linear (step_measurable m) (step_measurable (m/2)) (step_abs m) (step_abs (m/2))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,feynman_avoid hs (m^2),
    feynman_avoid hs ((m/2)^2)] with u hu h₁ h₂
  rw [mix_phase hm (mul_pos (parity_feynman_bounds hu).1 hs) h₁ h₂]

theorem mix_negative_cut {S m : ℝ} (hm : 0 < m) (hl : m^2 < S)
    (hu : S < 4*m^2) {z : ℂ} (hz : z ≠ 0) :
    (exampleCov m).cut S z < 0 ∧ parityPhaseCut (step m) S = 0 := by
  have hs := lt_trans (sq_pos_of_pos hm) hl
  have h₁ := step_cut_low hs hu.le
  refine ⟨?_,h₁⟩
  rw [Covariance.cut,mix_cut hm hs,h₁,step_cut _ hs,openingWeight_eq_of_nonneg (by positivity),
    mul_zero,zero_sub]
  apply mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr hz))
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply neg_lt_zero.mpr
  have h : 0 < 1-4*(m/2)^2/S := sub_pos.mpr ((div_lt_one hs).mpr (by linarith))
  positivity

end UV.ParityFinish
