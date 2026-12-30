import UV.FreeLength

/-! Invert the length quadrature without differentiating through a singular tip. The extension to negative values only serves to compute the ordinary derivative at the outer circle. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

def density (C u : ℝ) := 1 / √((max u 0)^3/3+C)
def radius (C u : ℝ) := 1 - ∫ z in 0..u,density C z
def w (C : ℝ) := Function.invFun (radius C)
def g (C r : ℝ) := √((w C r)^3/3+C)

theorem density_pos (h : 0<C) (u : ℝ) : 0 < density C u := by
  unfold density
  positivity

theorem density_cont (h : 0<C) : Continuous (density C) := by
  unfold density
  exact continuous_const.div (by fun_prop) (fun u => by positivity)

theorem radius_deriv (h : 0<C) (u : ℝ) : HasDerivAt (radius C) (-density C u) u :=
  ((density_cont h).integral_hasStrictDerivAt 0 u).hasDerivAt.const_sub 1

theorem radius_cont (h : 0<C) : Continuous (radius C) :=
  continuous_iff_continuousAt.mpr fun u => (radius_deriv h u).continuousAt

theorem radius_anti (h : 0<C) : StrictAnti (radius C) := by
  intro x y hxy
  have hc := density_cont h
  rw [radius,radius,←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) x) (hc.intervalIntegrable x y)]
  exact sub_lt_sub_left (lt_add_of_pos_right _ (intervalIntegral.integral_pos hxy hc.continuousOn
    (fun u _ => (density_pos h u).le) ⟨x,⟨le_rfl,hxy.le⟩,density_pos h x⟩)) _

theorem w_radius (h : 0<C) (u : ℝ) : w C (radius C u)=u :=
  Function.leftInverse_invFun (radius_anti h).injective u

theorem radius_w_near (h : 0<C) (t : ℝ) :
    ∀ᶠ s in 𝓝 (radius C t),radius C (w C s)=s := by
  have h' := radius_anti h
  filter_upwards [Icc_mem_nhds (h' (lt_add_one t)) (h' (sub_one_lt t))] with s hs
  exact Function.invFun_eq (intermediate_value_univ _ _ (radius_cont h) hs)

theorem w_cont (h : 0<C) (t : ℝ) : ContinuousAt (w C) (radius C t) := by
  rw [ContinuousAt,w_radius h]
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [radius_w_near h t,Iio_mem_nhds (radius_anti h hy)] with s hs hk
    exact (radius_anti h).lt_iff_gt.mp (by rwa [hs])
  · intro y hy
    filter_upwards [radius_w_near h t,Ioi_mem_nhds (radius_anti h hy)] with s hs hk
    exact (radius_anti h).lt_iff_gt.mp (by rwa [hs])

theorem w_at (h : 0<C) (hu : 0 ≤ u) :
    HasDerivAt (w C) (-g C (radius C u)) (radius C u) := by
  have hi := HasDerivAt.of_local_left_inverse (w_cont h u) (radius_deriv h _)
    (neg_ne_zero.mpr (density_pos h _).ne') (radius_w_near h u)
  simpa [g,density,w_radius h,max_eq_left hu] using hi

theorem radius_zero (C : ℝ) : radius C 0=1 := by simp [radius]

theorem radius_depth (H : normal C) (ht : 0<t) : radius C (1/t^2) = depth C t := by
  have hc := density_cont H.1
  have hl : Tendsto (fun s : ℝ => radius C (1/s^2)) atTop (𝓝 1) := by
    have hc' := (radius_cont H.1).continuousAt (x:=0)
    rw [ContinuousAt,radius_zero] at hc'
    exact hc'.comp (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
  have he : ∀ᶠ s in atTop,radius C (1/t^2)+depth C s=radius C (1/s^2)+depth C t := by
    filter_upwards [eventually_ge_atTop t] with s hs
    have had := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hc.intervalIntegrable 0 (1/s^2)) (hc.intervalIntegrable (1/s^2) (1/t^2))
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      ((length_cont H.1).intervalIntegrable 0 t) ((length_cont H.1).intervalIntegrable t s)
    have e : (∫ z in (1/s^2)..(1/t^2),density C z) = ∫ x in t..s,2/speed C x := by
      have hh := quadrature_change H.1 ht hs 0
      simp only [Nat.mul_zero,Nat.zero_add,pow_one,pow_zero,one_mul] at hh
      rw [← hh]
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ ht.le hs 2))] at hz
      have hp : 0 ≤ z := le_trans (by positivity) hz.1
      simp [density,max_eq_left hp]
    rw [e] at had
    unfold radius depth
    linarith
  linarith [tendsto_nhds_unique (H.2.const_add (radius C (1/t^2)))
    ((hl.add_const (depth C t)).congr' (he.mono fun _ h => h.symm))]

end UV.FreeSlope
