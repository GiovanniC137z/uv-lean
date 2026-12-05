import UV.SectorPlaneVirtualContour
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A smooth test detects the virtual contour defect for every positive
depth and mass, including at depths where the delta coefficient vanishes. -/
noncomputable section
namespace UV.SectorPlane
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff NNReal
open UV.Carrier

private theorem massive_pv_cancel_normal {m : ℝ} (hm : 0 < m) {g : MassiveMomentum → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    massiveShellPV (m^2 / 4) m (fun q => massiveD m q * g q) = ∫ q, g q := by
  let f (q : MassiveMomentum) := massiveD m q * g q
  have hD : ContDiff ℝ ∞ (massiveD m) := ((contDiff_fst.pow 2).sub (contDiff_snd.norm_sq ℝ)).sub contDiff_const
  have hf : ContDiff ℝ ∞ f := hD.mul hg
  have hfs : HasCompactSupport f := hs.mul_left
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfs hf (by simp)
  apply tendsto_nhds_unique (pole_pv_full_massive_shell_limit (m := m) (b := m^2/4) (by positivity)
    (by linarith [sq_nonneg m]) hL hfs)
  apply tendsto_integral_filter_of_dominated_convergence (fun q => ‖g q‖) _ _
    (hg.continuous.integrable_of_hasCompactSupport hs).norm
  · filter_upwards [massiveD_nonzero_ae m] with q hq
    have hc : ContinuousAt (fun h : ℝ => massiveD m q / ((massiveD m q)^2 + h^2) * f q) 0 :=
      (continuousAt_const.div (by fun_prop) (by simpa using (sq_pos_of_ne_zero hq).ne')).mul continuousAt_const
    convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) using 2
    dsimp [f]
    field_simp [hq]
    ring
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    exact (((continuous_iff_continuousAt.mpr fun D => (polePV_hasDerivAt hp D).continuousAt).comp
      (massiveD_continuous m)).mul hf.continuous).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    refine Eventually.of_forall fun q => ?_
    let D := massiveD m q
    have hpos : 0 < D^2 + h^2 := by positivity
    have he : polePV h D * f q = (D^2 / (D^2 + h^2)) * g q := by unfold polePV f; dsimp [D]; ring
    rw [he, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hpos).mpr (by linarith [sq_nonneg h]))

private theorem continuous_timelike_sine (a : ℝ) : Continuous (stableTimelikeSine a) := by
  have he : stableTimelikeSine a = fun w => Real.sin (a * Real.sqrt w) := by
    funext w
    by_cases h : 0 < w
    · simp [stableTimelikeSine, h]
    · simp [stableTimelikeSine, h, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]
  rw [he]
  fun_prop

/-- Testing on the defining function times a smooth compact packet erases
the shell delta and cancels the principal-value denominator. -/
theorem contour_defect_on_normal_test {m : ℝ} (hm : 0 < m) (a : ℝ) {g : MassiveMomentum → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    let f := fun q => massiveD m q * g q
    fullShellTest m f = 0 ∧ stableMassiveSinePV (m^2/4) a m f =
      ∫ q, stableTimelikeSine a (shellSquare q.1 q.2) * g q := by
  dsimp only
  have hzero (p : Spatial) :
      massiveD m (shellFrequency m p,p) = 0 ∧ massiveD m (-shellFrequency m p,p) = 0 := by
    simp [massiveD, shellSquare, shell_frequency_square]
  constructor
  · simp [fullShellTest, (hzero _).1, (hzero _).2]
  · rw [stableMassiveSinePV, massive_pv_cancel_normal hm hg hs, ← integral_const_mul]
    let S (q : MassiveMomentum) := stableTimelikeSine a (shellSquare q.1 q.2)
    have hI : Integrable (fun q => (S q - Real.sin (a*m)) * g q) :=
      (((continuous_timelike_sine a).comp shellSquare_continuous).sub continuous_const |>.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
    have he : (∫ q : MassiveMomentum, ((S q - Real.sin (a*m)) / massiveD m q) *
        (massiveD m q * g q)) = ∫ q, (S q - Real.sin (a*m)) * g q := by
      apply integral_congr_ae
      filter_upwards [massiveD_nonzero_ae m] with q hq
      field_simp [hq]
    rw [he, ← integral_add ((hg.continuous.integrable_of_hasCompactSupport hs).const_mul _) hI]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => by dsimp [S]; ring

private theorem exists_positive_sine_test {a : ℝ} (ha : 0 < a) :
    ∃ g : MassiveMomentum → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      0 < ∫ q, stableTimelikeSine a (shellSquare q.1 q.2) * g q := by
  let t := Real.pi / (2*a)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsine : stableTimelikeSine a (t^2) = 1 := by
    rw [stableTimelikeSine, if_pos (sq_pos_of_pos ht), Real.sqrt_sq ht.le,
      show a*t = Real.pi / 2 by dsimp [t]; field_simp, Real.sin_pi_div_two]
  obtain ⟨r,hr,hpos⟩ := Metric.mem_nhds_iff.mp ((continuous_timelike_sine a).continuousAt.eventually
    (lt_mem_nhds (show 0 < stableTimelikeSine a (t^2) by rw [hsine]; norm_num)))
  let B : ContDiffBump (t^2) := ⟨r/2,r,by positivity,by linarith⟩
  let T : ContDiffBump t := ⟨1,2,by norm_num,by norm_num⟩
  let P : ContDiffBump (0 : Spatial) := ⟨1,2,by norm_num,by norm_num⟩
  let w (q : MassiveMomentum) := shellSquare q.1 q.2
  let g (q : MassiveMomentum) := B (w q) * (T q.1 * P q.2)
  have hw : ContDiff ℝ ∞ w := (contDiff_fst.pow 2).sub (contDiff_snd.norm_sq ℝ)
  have hg : ContDiff ℝ ∞ g := (B.contDiff.comp hw).mul ((T.contDiff.comp contDiff_fst).mul (P.contDiff.comp contDiff_snd))
  have hgs : HasCompactSupport g := by
    apply HasCompactSupport.intro (T.hasCompactSupport.prod P.hasCompactSupport)
    intro q hq
    by_cases ht : q.1 ∈ tsupport (T : ℝ → ℝ)
    · have hp : q.2 ∉ tsupport (P : Spatial → ℝ) := fun hp => hq ⟨ht,hp⟩
      simp [g,image_eq_zero_of_notMem_tsupport hp]
    · simp [g,image_eq_zero_of_notMem_tsupport ht]
  refine ⟨g,hg,hgs,?_⟩
  have hc := ((continuous_timelike_sine a).comp hw.continuous).mul hg.continuous
  apply integral_pos_of_integrable_nonneg_nonzero (x := (t,(0 : Spatial))) hc
    (hc.integrable_of_hasCompactSupport hgs.mul_left)
  · intro q
    by_cases hb : B (w q) = 0
    · simp [g,hb]
    · have hmem : w q ∈ ball (t^2) r := by
        change w q ∈ ball (t^2) B.rOut
        rw [← B.support_eq]
        exact hb
      exact mul_nonneg (le_of_lt (hpos hmem)) (mul_nonneg B.nonneg (mul_nonneg T.nonneg P.nonneg))
  · simp [g,w,shellSquare,hsine, B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le),
      T.one_of_mem_closedBall (mem_closedBall_self T.rIn_pos.le),
      P.one_of_mem_closedBall (mem_closedBall_self P.rIn_pos.le)]

/-- At every positive depth and positive mass, a compact smooth test has
zero physical sheet sum and a strictly positive physical-minus-virtual
defect. This includes the depths with cos(am)=1. -/
theorem Plane.virtual_contour_defect_witness {E : Type*} [NormedAddCommGroup E] (d : Plane E)
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    ∃ f : MassiveMomentum → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      d.freeWightmanGreater m f + d.freeWightmanLesser m f = 0 ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun h => directed ((d.freeWightmanGreater m f +
        d.freeWightmanLesser m f : ℝ) : ℂ) - (d.virtualContourPair .ascending a m f h +
          d.virtualContourPair .descending a m f h)) poleBoundaryHeights (𝓝 (directed (c : ℂ))) := by
  obtain ⟨g,hg,hs,hpos⟩ := exists_positive_sine_test ha
  let f (q : MassiveMomentum) := massiveD m q * g q
  have hD : ContDiff ℝ ∞ (massiveD m) := ((contDiff_fst.pow 2).sub (contDiff_snd.norm_sq ℝ)).sub contDiff_const
  have hf : ContDiff ℝ ∞ f := hD.mul hg
  have hfs : HasCompactSupport f := hs.mul_left
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfs hf (by simp)
  obtain ⟨hz,hpv⟩ := contour_defect_on_normal_test hm a hg hs
  change fullShellTest m f = 0 at hz
  change stableMassiveSinePV (m^2/4) a m f = _ at hpv
  have hW := (d.free_wightman_sheets m f).2.2
  refine ⟨f,hf,hfs,by rw [hW,hz,mul_zero],_,mul_pos (by norm_num : (0:ℝ) < 2) hpos,?_⟩
  rw [hW]
  simpa only [hz, hpv, mul_zero, add_zero] using d.virtual_contour_defect ha.le hm hL hfs

end UV.SectorPlane
