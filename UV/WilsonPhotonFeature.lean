import UV.WilsonChargeMeasured
import UV.ContinueWilsonVisitedMatrix
import UV.ContinueWilsonVisitLengthTest
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Fourier features of an integrated transverse photon on the physical
unit axes. All modes share the same positive visited depth. -/
noncomputable section
namespace UV.WilsonCharge
open Real Matrix Finset Filter MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
abbrev VisitDepth := Set.Ioi (0:ℝ)
abbrev HopLength := Set.Icc (1:ℝ) 2
abbrev IntervalSlot := Fin 4 × VisitDepth × HopLength × Torus
abbrev PhotonFiber := EuclideanSpace ℂ (Fin 4)
abbrev PhotonHilbert := ℓ²(TorusMode,PhotonFiber)

def segmentCharacter (p : TorusMode) (j : Fin 4) (l : ℝ) (x : Torus) :=
  torusCharacter p x * wilsonSegmentMark (p j) l

theorem segment_character_integral (p : TorusMode) (j : Fin 4) (h : ℝ) (x : Torus) :
    segmentCharacter p j h x = ∫ t in (0:ℝ)..h, torusCharacter p (x+wilsonAxisDisplacement j t) := by
  rw [segmentCharacter,wilsonSegmentMark,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [wilson_torus_character_shift]
  congr 2
  push_cast
  ring

theorem segment_character_reverse (p : TorusMode) (j : Fin 4) (h : ℝ) (x : Torus) :
    segmentCharacter p j (-h) x = -segmentCharacter p j h (x-wilsonAxisDisplacement j h) := by
  let f := fun t => torusCharacter p (x+wilsonAxisDisplacement j t)
  have eq (t : ℝ) : torusCharacter p (x-wilsonAxisDisplacement j h+wilsonAxisDisplacement j t)=f (t-h) := by
    dsimp only [f]; rw [axis_displacement_sub]; congr 1; abel
  simp only [segment_character_integral,eq]
  rw [intervalIntegral.integral_comp_sub_right,zero_sub,sub_self,intervalIntegral.integral_symm]

def visitRootColumn (L : ℝ) (p : TorusMode) (j : Fin 4) : PhotonFiber :=
  WithLp.toLp 2 ((wilsonVisitRoot L p).col j)

theorem visit_root_column_gram {L : ℝ} (hL : 0≤L) (p : TorusMode) (i j : Fin 4) :
    ⟪visitRootColumn L p i,visitRootColumn L p j⟫_ℂ=wilsonVisitedMatrix L p i j := by
  rw [wilson_visit_root_gram hL,PiLp.inner_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  change wilsonVisitRoot L p k j * conj (wilsonVisitRoot L p k i)=
    conj (wilsonVisitRoot L p k i)*wilsonVisitRoot L p k j
  ring

def photonMode (t : IntervalSlot) (p : TorusMode) : PhotonFiber :=
  if p=0 then 0 else segmentCharacter p t.1 t.2.2.1 t.2.2.2 • visitRootColumn t.2.1 p t.1

private theorem mode_variance (t : IntervalSlot) {p : TorusMode} (hp : p≠0) :
    ‖photonMode t p‖^2=‖wilsonSegmentMark (p t.1) t.2.2.1‖^2*(wilsonVisitedMatrix t.2.1 p t.1 t.1).re := by
  rw [photonMode,if_neg hp,norm_smul,mul_pow,segmentCharacter,norm_mul,torusCharacter_point_norm,one_mul]
  rw [norm_sq_eq_re_inner (𝕜:=ℂ) (visitRootColumn _ _ _),visit_root_column_gram t.2.1.2.le]
  rfl

private theorem photon_mode_budget (t : IntervalSlot) :
    (∑' p, ENNReal.ofReal (‖photonMode t p‖^2)) ≤ 8*wilsonVisitBudget t.2.1 := by
  let L := (t.2.1:ℝ)
  let j := t.1
  have bd (p : TorusMode) : ENNReal.ofReal (‖photonMode t p‖^2) ≤ 8*wilsonPhotonAxisWeight (wilsonVisitedMatrix L) p j := by
    by_cases hz : p=0
    · simp [photonMode,hz]
    rw [mode_variance t hz,wilsonPhotonAxisWeight,if_neg hz,show (8:ℝ≥0∞)=ENNReal.ofReal 8 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    let d := (wilsonVisitedMatrix L p j j).re
    have hd : 0≤d := by
      change 0≤(wilsonVisitedMatrix L p j j).re
      rw [←visit_root_column_gram t.2.1.2.le]
      exact (sq_nonneg ‖visitRootColumn t.2.1 p j‖).trans_eq (norm_sq_eq_re_inner (𝕜:=ℂ) (visitRootColumn t.2.1 p j))
    have hwin := wilson_segment_window (show |(t.2.2.1:ℝ)|≤2 by rw [abs_of_nonneg (zero_le_one.trans t.2.2.1.2.1)]; exact t.2.2.1.2.2) (p j)
    exact (mul_le_mul_of_nonneg_right hwin hd).trans_eq (by dsimp [j,d]; ring)
  rw [←wilson_visited_matrix_budget]
  apply (ENNReal.tsum_le_tsum bd).trans
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_left' (ENNReal.tsum_le_tsum fun p => single_le_sum
    (f:=fun k => wilsonPhotonAxisWeight (wilsonVisitedMatrix L) p k)
    (fun _ _ => zero_le _) (mem_univ j)) 8

theorem photon_mode_square (t : IntervalSlot) : Summable (fun p => ‖photonMode t p‖^2) := by
  have fin : (∑' p, ENNReal.ofReal (‖photonMode t p‖^2))≠⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
      (((wilson_budget_sharp_bounds t.2.1.2).1.trans_lt ENNReal.ofReal_lt_top).ne)) (photon_mode_budget t)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal fin

def photonFeature (t : IntervalSlot) : PhotonHilbert :=
  ⟨photonMode t,memℓp_gen (by simpa using photon_mode_square t)⟩

/-- Uniform one-interval variance at its actual return depth, independent
of the starting point, physical axis and allowed hop length. -/
theorem interval_variance_bound (t : IntervalSlot) :
    ‖photonFeature t‖^2 ≤ (8*312*(1+|wilsonAxisSum|))/√(t.2.1:ℝ) := by
  have eq : ‖photonFeature t‖^2=∑' p, ‖photonMode t p‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (photonFeature t)
  have h := (photon_mode_budget t).trans (mul_le_mul_left' (wilson_budget_sharp_bounds t.2.1.2).1 8)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (photon_mode_square t),
    ←eq,show (8:ℝ≥0∞)=ENNReal.ofReal 8 by norm_num,←ENNReal.ofReal_mul (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h |>.trans_eq (by ring)

private theorem root_measurable (p : TorusMode) (i j : Fin 4) :
    Measurable (fun L : VisitDepth => wilsonVisitRoot L p i j) := by
  by_cases hq : ‖wilsonIntegerMomentum p‖^2=0
  · simp [wilsonVisitRoot,hq]
  have hz : 0<‖wilsonIntegerMomentum p‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq)
  have hf (L : VisitDepth) : wilsonVisitFactor L (‖wilsonIntegerMomentum p‖^2)=_ :=
    (if_neg L.2.ne').trans (wilson_visit_closed_form L.2 hz)
  simp only [wilsonVisitRoot,hf]
  fun_prop

theorem photon_mode_measurable (p : TorusMode) : Measurable (fun t : IntervalSlot => photonMode t p) := by
  cases eq_or_ne p 0 with
  | inl hp => simp [photonMode,hp]
  | inr hp =>
    apply measurable_from_prod_countable_right
    intro j
    simp only [photonMode,if_neg hp,segmentCharacter]
    apply Measurable.smul
    · exact ((torusCharacter p).continuous.measurable.comp measurable_snd.snd).mul
        ((wilson_segment_continuous _).measurable.comp (measurable_subtype_coe.comp measurable_snd.fst))
    · apply (PiLp.continuous_toLp 2 _).measurable.comp
      exact measurable_pi_lambda _ fun i => (root_measurable p i j).comp measurable_fst

theorem photon_feature_strong : StronglyMeasurable photonFeature := by
  classical
  let f (s : Finset TorusMode) (t : IntervalSlot) := ∑ p ∈ s,lp.single 2 p (photonMode t p)
  apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset TorusMode)) (f:=f)
  · intro s
    have h := Finset.stronglyMeasurable_sum s fun p _ => (lp.singleContinuousLinearMap ℂ (fun _ : TorusMode => PhotonFiber) 2 p).continuous.comp_stronglyMeasurable
      (photon_mode_measurable p).stronglyMeasurable
    convert h using 1
    funext t
    simp only [f,Finset.sum_apply,lp.singleContinuousLinearMap_apply]
  · exact tendsto_pi_nhds.mpr fun t => lp.hasSum_single ENNReal.ofNat_ne_top (photonFeature t)

/-- The full covariance of two oriented forward interval readouts at a
common depth, with the physical transverse matrix and both segment factors. -/
theorem interval_covariance (L : VisitDepth) (i j : Fin 4) (a b : HopLength) (x y : Torus) :
    HasSum (fun p : TorusMode => if p=0 then 0 else
      (conj (segmentCharacter p i a x)*wilsonVisitedMatrix L p i j*segmentCharacter p j b y).re)
      (inner ℝ (photonFeature (i,L,a,x)) (photonFeature (j,L,b,y))) := by
  convert lp.hasSum_inner (𝕜:=ℝ) (photonFeature (i,L,a,x)) (photonFeature (j,L,b,y)) using 1
  funext p
  symm
  change inner ℝ (photonMode (i,L,a,x) p) (photonMode (j,L,b,y) p)=_
  by_cases hp : p=0
  · simp [photonMode,hp]
  rw [real_inner_eq_re_inner ℂ]
  simp only [photonMode,if_neg hp,inner_smul_left,inner_smul_right,visit_root_column_gram L.2.le]
  exact congrArg Complex.re (mul_comm _ _)

end UV.WilsonCharge
