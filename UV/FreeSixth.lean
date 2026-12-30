import UV.FreeDepthBounds

/-! The r³-scaled speed differs from 24 by at most 72 C r⁶ at sufficiently small radius. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

theorem pinch {x y d : ℝ} (hx : 0<x) (hy : 0<y) (hd : 0<d)
    (h : x^2=1/3+d) (h' : y^2=1/3) (ht : 0<t)
    (hl : 2*t/x ≤ r) (hu : r ≤ 2*t/y) :
    |r^3*(x/t^3)-24|≤72*d := by
  have hi : 24-72*d ≤ 8/x^2 := by
    rw [le_div_iff₀ (by positivity),h]
    nlinarith [sq_nonneg d]
  have he : 8*x/y^3 ≤ 24+72*d := by
    have hh : x≤y*(1+3*d) := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
      rw [mul_pow,h,h']
      nlinarith [sq_nonneg d]
    rw [div_le_iff₀ (by positivity),show y^3=y*(1/3) by rw [pow_succ,h'];ring]
    linarith only [hh]
  have hr := lt_of_lt_of_le (by positivity : 0<2*t/x) hl
  have hlo : 8/x^2 ≤ r^3*(x/t^3) := by
    rw [show 8/x^2=(2*t/x)^3*(x/t^3) by field_simp;ring]
    gcongr
  have hhi : r^3*(x/t^3)≤8*x/y^3 := by
    rw [show 8*x/y^3=(2*t/y)^3*(x/t^3) by field_simp;ring]
    gcongr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem g_order (H : normal C) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |r^3*g C r-24|≤72*C*r^6 := by
  refine depth_transfer H _ ?_
  filter_upwards [speed_near H.1,inside] with t hs ht
  have ht' := ht.1
  obtain ⟨hl,hu⟩ := depth_bounds H.1 ht'
  have ht'' : t≤depth C t :=
    le_trans (by rw [le_div_iff₀ (speed_pos H.1 _)];nlinarith) hl
  rw [(at_depth H ht').2]
  have hc := H.1
  have hy : speed C 0^2=1/3 := by simp [speed_square hc]
  refine (pinch (speed_pos hc _) (speed_pos hc _) (by positivity)
    (speed_square hc t) hy ht' hl hu).trans ?_
  rw [←mul_assoc]
  gcongr

theorem inv_square {x : ℝ} (hx : 12≤x) :
    |1/x^2-1/576|≤|x-24| := by
  have hp : 0<x := by linarith
  rw [show 1/x^2-1/576=-(x-24)*((x+24)/(576*x^2)) by field_simp;ring,
    abs_mul,abs_neg,abs_of_pos (by positivity : 0<(x+24)/(576*x^2))]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_iff₀ (by positivity)).mpr (by nlinarith))

theorem inverse_order (H : normal C) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |1/g C r^2-r^6/576| ≤ (72*C)*r^12 := by
  filter_upwards [inside,g_order H,(g_tip H).eventually (Icc_mem_nhds (by norm_num : (12:ℝ)<24)
    (by norm_num : (24:ℝ)<36))] with r hr he hn
  obtain ⟨hl,_⟩ := hn
  have hg := g_pos H hr
  have hp := hr.1
  have eq : 1/g C r^2-r^6/576=r^6*(1/(r^3*g C r)^2-1/576) := by field_simp
  rw [eq,abs_mul,abs_of_pos (by positivity : 0<r^6)]
  exact (mul_le_mul_of_nonneg_left ((inv_square hl).trans he)
    (by positivity : 0≤r^6)).trans_eq (by ring)

end UV.FreeSlope
