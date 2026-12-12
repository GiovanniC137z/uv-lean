import UV.ParityFinishMix

/-! Separating the two parities on independent flavor diagonals. The
trace logarithm now carries two positive steps at the same physical
mass, with no lower negative step. -/
noncomputable section
open Set Matrix MeasureTheory Filter Real
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

def independent (m : ℝ) (z : ℂ) : Mat 2 :=
  !![(z+m)⁻¹,0;0,(z-m)⁻¹]

theorem two_trace (m : ℝ) (z : ℂ) :
    (traceLog (independent m z)).im = ((z+m)⁻¹).arg + ((z-m)⁻¹).arg := by
  let f : Fin 2 → ℂ := ![(z+m)⁻¹,(z-m)⁻¹]
  have he : roots f = (independent m z).charpoly.roots := by
    apply (det_eq_iff _ _).mp
    intro w
    simp [det_fin_two,f,independent,Matrix.scalar,Fin.prod_univ_two]
  rw [trace_list _ he,Fin.sum_univ_two]
  rfl

theorem independent_phase {G : Covariance 2} {v m : ℝ} (hm : 0 < m)
    (hG : ∀ z, z.im ≠ 0 → G.G z = independent m z)
    (hv : 0 < v) (hn : v ≠ m^2) :
    G.phase v = 2*step m v := by
  let x := √v
  have hx : 0 < x := sqrt_pos_of_pos hv
  have hs : x^2 = v := sq_sqrt hv.le
  have hp : x-m ≠ 0 := by
    intro h
    exact hn (hs.symm.trans (congrArg (fun y : ℝ => y^2) (sub_eq_zero.mp h)))
  have hplus (a : ℝ) (h : x+a ≠ 0) :
      Tendsto (fun t => ((root v t + a)⁻¹).arg) (𝓝[>] 0)
        (𝓝 (1 * if (x+a)⁻¹ < 0 then π else 0)) := by
    apply arg_limit (inv_ne_zero h)
    · simp only [Complex.ofReal_inv,Complex.ofReal_add]
      exact ((root_at_zero hv).add_const (a:ℂ)).inv₀ (by exact_mod_cast h)
    intro t ht
    have hi : (root v t + a).im < 0 := by simp [(root_quadrant v ht).2]
    have hn : root v t + a ≠ 0 := fun e => hi.ne (by rw [e];rfl)
    rw [Complex.arg_of_im_pos,one_mul]
    rw [Complex.inv_im]
    exact div_pos (neg_pos.mpr hi) (Complex.normSq_pos.mpr hn)
  have hminus (a : ℝ) (h : -x+a ≠ 0) :
      Tendsto (fun t => ((-root v t + a)⁻¹).arg) (𝓝[>] 0)
        (𝓝 (-1 * if (-x+a)⁻¹ < 0 then π else 0)) := by
    apply arg_limit (inv_ne_zero h)
    · simp only [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_neg]
      exact ((root_at_zero hv).neg.add_const (a:ℂ)).inv₀ (by exact_mod_cast h)
    intro t ht
    have hi : 0 < (-root v t + a).im := by simp [(root_quadrant v ht).2]
    have hn : -root v t + a ≠ 0 := fun e => hi.ne' (by rw [e];rfl)
    rw [Complex.arg_of_im_neg,neg_one_mul]
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hi) (Complex.normSq_pos.mpr hn)
  have h₁ := hplus m (by positivity)
  have h₂ := hplus (-m) (by intro h; apply hp; linarith)
  have h₃ := hminus m (by intro h; apply hp; linarith)
  have h₄ := hminus (-m) (by linarith)
  have ht := (((h₁.add h₂).add (h₃.add h₄)).neg).div_const π
  simp only [inv_neg'',Complex.ofReal_neg,←sub_eq_add_neg,one_mul,neg_one_mul] at ht
  apply Covariance.phase_at
  have a₁ : ¬ (x+m < 0) := by linarith
  have a₄ : -x-m < 0 := by linarith
  have converge : Tendsto (fun t =>
      -((((root v t + m)⁻¹).arg + ((root v t - m)⁻¹).arg) +
          (((-root v t + m)⁻¹).arg + ((-root v t - m)⁻¹).arg))/π)
      (𝓝[>] 0) (𝓝 (2*step m v)) := by
    rcases lt_or_gt_of_ne hn with h|h
    · have hx' : x < m := (sq_lt_sq₀ hx.le hm.le).mp (by linarith)
      simpa [step,h.not_gt,a₁,a₄,show x-m<0 by linarith,show ¬(-x+m<0) by linarith] using ht
    · have hx' : m < x := (sq_lt_sq₀ hm.le hx.le).mp (by linarith)
      have he : (π + π)/π = (2:ℝ) := by field_simp; ring
      simpa [step,h,a₁,a₄,show ¬(x-m<0) by linarith,show -x+m<0 by linarith,he] using ht
  apply converge.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hq := (root_quadrant v (show 0 < t from ht)).2
  simp [Covariance.interior,Covariance.psi,hG _ hq.ne,
    hG (-root v t) (by simpa using hq.ne),two_trace]
  ring

theorem independent_cut {G : Covariance 2} {S m : ℝ} (hm : 0 < m)
    (hG : ∀ z, z.im ≠ 0 → G.G z = independent m z) (hs : 0 < S) :
    parityPhaseCut G.phase S = 2*parityPhaseCut (step m) S := by
  unfold parityPhaseCut
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,feynman_avoid hs (m^2)] with u hu h
  rw [independent_phase hm hG (mul_pos (parity_feynman_bounds hu).1 hs) h]
  ring


private theorem inv_neg_im {z : ℂ} (h : 0 < z.im) : (z⁻¹).im < 0 := by
  rw [Complex.inv_im]
  apply div_neg_of_neg_of_pos (neg_lt_zero.mpr h)
  exact Complex.normSq_pos.mpr (fun he => h.ne' (by rw [he];rfl))

def independentCov (m : ℝ) : Covariance 2 where
  G := independent m
  upper := by
    intro z hz
    have hp : z+m ≠ 0 := by
      intro h
      have ht := congrArg Complex.im h
      simp at ht
      exact (show 0 < z.im from hz).ne' ht
    have hn : z-m ≠ 0 := by
      intro h
      have ht := congrArg Complex.im h
      simp at ht
      exact (show 0 < z.im from hz).ne' ht
    apply ContinuousAt.continuousWithinAt
    have hc : Continuous (fun p : ℂ × ℂ => (!![p.1,0;0,p.2] : Mat 2)) := by
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    exact hc.continuousAt.comp (((continuousAt_id.add continuousAt_const).inv₀ hp).prodMk_nhds
      ((continuousAt_id.sub continuousAt_const).inv₀ hn))
  sign := by
    intro z hz v hv
    have hp := inv_neg_im (z:=z+m) (by simpa)
    have hn := inv_neg_im (z:=z-m) (by simpa)
    have he : star v ⬝ᵥ ((independent m z) *ᵥ v) =
        (Complex.normSq (v 0) : ℂ) * (z+m)⁻¹ + (Complex.normSq (v 1):ℂ) * (z-m)⁻¹ := by
      simp [dotProduct,mulVec,Fin.sum_univ_two,independent,
        ← Complex.mul_conj]
      ring
    rw [he,Complex.add_im,Complex.mul_im,Complex.mul_im]
    simp only [Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re]
    by_cases h : v 0 = 0
    · have hh : v 1 ≠ 0 := fun e => hv (by ext i; fin_cases i; exact h; exact e)
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hp.le)
        (mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hh) hn)
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr h) hp)
      (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hn.le)
  reflect := by
    intro z _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [independent]

theorem two_species {m S : ℝ} (hm : 0 < m) (hS : 0 < S) :
    parityPhaseCut (independentCov m).phase S = 2 * (openingWeight (4*m^2/S)/6) := by
  rw [independent_cut hm (fun _ _ => rfl) hS,step_cut _ hS]

end UV.ParityFinish
