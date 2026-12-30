import UV.RegularOptical

/-! Comparison in the integrated flux formulation on a regular collar.
No derivative of the flux of the solution is required. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.OpticalCollar
variable {b k : ℝ} {P h v : ℝ → ℝ}

theorem integrated_min {R : ℝ}  (p u η : ℝ → ℝ)
    (hp : ∀ r ∈ Ioo (0 : ℝ) R, 0 < p r)
    (hC : ContinuousOn u (Icc (0 : ℝ) R)) (h0 : 0 ≤ u 0) (hR : 0 ≤ u R)
    (hu : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt u (p r * η r) r)
    (hη : ∀ x y : ℝ,0<x → x<y → y<R → (∀ r∈Icc x y,u r<0) → η y<η x) :
    ∀ r∈Icc 0 R, 0≤u r := by
  intro r hr
  by_contra! hneg
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r, hr⟩ hC
  have hn : u x < 0 := (hmin hr).trans_lt hneg
  have hxl : 0 < x := lt_of_le_of_ne hx.1 fun he => by rw [← he] at hn; linarith
  have hxr : x < R := lt_of_le_of_ne hx.2 fun he => by rw [he] at hn; linarith
  have hxi : x ∈ Ioo (0 : ℝ) R := ⟨hxl, hxr⟩
  have hz := (hmin.isLocalMin (Icc_mem_nhds hxl hxr)).hasDerivAt_eq_zero (hu x hxi)
  have hηx : η x = 0 := (mul_eq_zero.mp hz).resolve_left (hp x hxi).ne'
  have hnear := (hu x hxi).continuousAt (Iio_mem_nhds hn)
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp hnear
  let b := min (x + ε / 2) ((x + R) / 2)
  have hxb : x < b := lt_min (by linarith) (by linarith)
  have hbR : b < R := (min_le_right _ _).trans_lt (by linarith)
  have hwin {t : ℝ} (ht : t ∈ Icc x b) : t ∈ Ioo (0 : ℝ) R :=
    ⟨hxl.trans_le ht.1, ht.2.trans_lt hbR⟩
  have hnegative {t : ℝ} (ht : t ∈ Icc x b) : u t < 0 := by
    apply hε'
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2.trans (min_le_left (x + ε / 2) ((x + R) / 2))]
  have huanti : StrictAntiOn u (Icc x b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x b)
      (hC.mono fun _ ht => ⟨(hwin ht).1.le, (hwin ht).2.le⟩)
    intro t ht
    have ht' := interior_subset ht
    rw [(hu t (hwin ht')).deriv]
    apply mul_neg_of_pos_of_neg (hp t (hwin ht'))
    rw [← hηx]
    exact hη x t hxl (by rw [interior_Icc] at ht;exact ht.1) (hwin ht').2
      (fun r hr => hnegative ⟨hr.1,hr.2.trans ht'.2⟩)
  exact (huanti ⟨le_rfl, hxb.le⟩ ⟨hxb.le, le_rfl⟩ hxb).not_ge
    (hmin ⟨hxl.le.trans hxb.le, hbR.le⟩)

end UV.OpticalCollar
