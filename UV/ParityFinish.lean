import UV.ParityFinishDiagonal

/-! Dirac equality in the parity-even phase integral. The determinant
coordinate is fixed up to its real reference constant. The statement
does not determine an individual open flavor propagator. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace UV.ParityFinish

theorem log_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℝ) :
    (∫ v in Ioi (m^2), (x+v)⁻¹ - (y+v)⁻¹) = log (y+m^2)-log (x+m^2) := by
  let g := fun v => log (x+v)-log (y+v)
  have hd (v) (hv : v ∈ Ici (m^2)) :
      HasDerivAt g ((x+v)⁻¹-(y+v)⁻¹) v := by
    have h : 0 ≤ v := (sq_nonneg _).trans hv
    simpa [g,one_div] using ((((hasDerivAt_id v).const_add x).log
      (by positivity : x+v ≠ 0)).sub (((hasDerivAt_id v).const_add y).log
      (by positivity : y+v ≠ 0)))
  have hden : Tendsto (fun v : ℝ => y+v) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hlim : Tendsto (fun v : ℝ => 1+(x-y)/(y+v)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := x-y)).div_atTop hden)
  have hg : Tendsto g atTop (𝓝 0) := by
    have hh := hlim.log one_ne_zero
    rw [log_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
    dsimp only [g]
    rw [←log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hi : IntegrableOn (fun v => (x+v)⁻¹-(y+v)⁻¹) (Ioi (m^2)) := by
    rcases le_total x y with h|h
    · apply integrableOn_Ioi_deriv_of_nonneg' hd _ hg
      intro v hv
      have hp : 0 < v := (sq_nonneg _).trans_lt hv
      exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
    · apply integrableOn_Ioi_deriv_of_nonpos' hd _ hg
      intro v hv
      have hp : 0 < v := (sq_nonneg _).trans_lt hv
      exact sub_nonpos.mpr (inv_anti₀ (by positivity) (by linarith))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hg]
  unfold g
  ring

def referenceDifference (b : ℝ → ℝ) (x y : ℝ) :=
  (1/2:ℝ) * ∫ v in Ioi (0:ℝ), b v*((x+v)⁻¹-(y+v)⁻¹)

theorem step_reference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m N : ℝ) :
    referenceDifference (fun v => N*step m v) x y =
      (N/2)*log (y+m^2)-(N/2)*log (x+m^2) := by
  have he : (fun v => N*step m v*((x+v)⁻¹-(y+v)⁻¹)) =
      (Ioi (m^2)).indicator (fun v => N*((x+v)⁻¹-(y+v)⁻¹)) := by
    ext v
    by_cases h : m^2 < v <;> simp [step,h,Set.indicator]
  rw [referenceDifference,he,setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi (sq_nonneg _)),integral_const_mul,log_difference hx hy]
  ring

theorem saturation_reference {n : ℕ} {G : Covariance n} {m x y : ℝ}
    (A : Atom G m n) (hm : 0 < m) (f : ℝ → ℂ) (h : Optical A f)
    (hgap : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), v ≤ m^2 → G.phase v ≤ 0)
    (hx : 0 < x) (hy : 0 < y) :
    referenceDifference G.phase x y =
      (n/2:ℝ)*log (y+m^2)-(n/2:ℝ)*log (x+m^2) := by
  rw [←step_reference hx hy]
  unfold referenceDifference
  congr 1
  apply integral_congr_ae
  filter_upwards [full_rank A hm f h hgap] with v hv
  rw [hv]

end UV.ParityFinish
