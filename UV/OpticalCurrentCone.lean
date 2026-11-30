import UV.ContinueWilsonSpinRotation
import UV.ContinueThinCurrentSmearing
import UV.ContinueHeatMaxwellChordMarks
import UV.FurtherOpticalProjector
import Mathlib.MeasureTheory.Measure.Prod

/-! The positive radial ground-band transition at separated times for the
degree-one optical hopping symbol on the fixed sector's spatial chart. -/
noncomputable section
namespace UV.OpticalCurrentCone
open Real MeasureTheory Set Matrix UV.SectorPlane UV.FurtherOptical
open scoped InnerProductSpace Topology ENNReal

abbrev Three := ChargeSpatialMomentum

/-- The actual directional derivative of the spatial symbol, before
multiplication by the velocity and contraction with the Dirac matrices. -/
def mark (τ : ℝ) (u : UnitVector Three) (q : Three) : Three :=
  exp (-(τ*‖q‖^2)) • (u.val-(2*τ*inner ℝ q u.val) • q)

theorem mark_derivative (τ : ℝ) (u : UnitVector Three) (q : Three) :
    HasDerivAt (fun t : ℝ => exp (-(τ*‖q+t • u.val‖^2)) • (q+t • u.val)) (mark τ u q) 0 := by
  let Y := fun t : ℝ => q+t • u.val
  have d : HasDerivAt Y u.val 0 := by simpa [Y] using ((hasDerivAt_id (0:ℝ)).smul_const u.val).const_add q
  have dn := (d.inner ℝ d)
  simp only [Y,zero_smul,add_zero,real_inner_self_eq_norm_sq,real_inner_comm u.val q] at dn
  have dr := (((dn.const_mul τ).neg.exp).smul d)
  convert dr using 1
  simp only [Pi.neg_apply,Y,zero_smul,add_zero,mark,smul_sub,smul_smul,real_inner_comm q u.val]
  module

theorem mark_bound {τ : ℝ} (hτ : 0≤τ) (u : UnitVector Three) (q : Three) : ‖mark τ u q‖≤3 := by
  let x := τ*‖q‖^2
  have hx : 0≤x := mul_nonneg hτ (sq_nonneg _)
  have e := exp_pos (-x)
  have le1 := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have cap : x*exp (-x)≤1 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [add_one_le_exp x]
  have inn := abs_real_inner_le_norm q u.val
  rw [u.property,mul_one] at inn
  have mag := norm_sub_le u.val ((2*τ*inner ℝ q u.val) • q)
  rw [u.property,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤2*τ by positivity)] at mag
  have pol : ‖u.val-(2*τ*inner ℝ q u.val) • q‖ ≤ 1+2*x := by
    apply mag.trans
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inn (show 0≤2*τ by positivity)) (norm_nonneg q)
    dsimp [x]; nlinarith only [h]
  rw [mark,norm_smul,Real.norm_of_nonneg e.le]
  nlinarith only [mul_le_mul_of_nonneg_left pol e.le,cap,le1]

abbrev chord := UV.HeatMaxwell.heatUnitLaw

instance chordProbability : IsProbabilityMeasure chord := ⟨by norm_num [chord,UV.HeatMaxwell.heatUnitLaw,Real.volume_Ioc]⟩

/-- The fixed radial transition measure is the common overlap of initial
and final radial preparations. The second coordinate averages the chord. -/
def projected (μ : Measure ℝ) (a τ : ℝ→ℝ) (v : ℝ) (u : UnitVector Three) (P k : Three) : Three :=
  ∫ z : ℝ×ℝ, (v*exp (-(a z.1*‖P‖))) • mark (τ z.1) u (k+z.2 • P) ∂(μ.prod chord)

theorem continuous_projected (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a τ : ℝ→ℝ} (ha : Measurable a) (hτ : Measurable τ) (apos : ∀ r,0≤a r) (tpos : ∀ r,0≤τ r)
    (v : ℝ) (u : UnitVector Three) (P : Three) : Continuous (projected μ a τ v u P) := by
  apply continuous_of_dominated (bound:=fun _ => |v| * 3)
  · intro k
    apply Measurable.aestronglyMeasurable
    unfold mark
    fun_prop
  · intro k
    filter_upwards with z
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    have e := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (apos z.1) (norm_nonneg P)))
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg v) e) (mark_bound (tpos _) _ _)
      (norm_nonneg _) (abs_nonneg _)
  · exact integrable_const _
  · filter_upwards with z
    unfold mark
    fun_prop

/-- At zero relative momentum the orbital derivative of the Gaussian
drops out of the transverse mark. Its remaining integral is strictly
positive for every nonzero positive finite radial overlap. -/
theorem projected_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (mass : μ univ≠0)
    {a τ : ℝ→ℝ} (ha : Measurable a) (hτ : Measurable τ) (apos : ∀ r,0≤a r) (tpos : ∀ r,0≤τ r)
    (v : ℝ) (u : UnitVector Three) (P : Three) (trans : inner ℝ P u.val=0) :
    let f := fun z : ℝ×ℝ => exp (-(a z.1*‖P‖))*exp (-(τ z.1*‖z.2 • P‖^2))
    (0 < ∫ z,f z ∂(μ.prod chord)) ∧
      projected μ a τ v u P 0 = (v*∫ z,f z ∂(μ.prod chord)) • u.val := by
  intro f
  let M := μ.prod chord
  have hm : Measurable f := by dsimp [f]; fun_prop
  have pos (z) : 0<f z := mul_pos (exp_pos _) (exp_pos _)
  have hi : Integrable f M := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (pos z).le]
    exact mul_le_one₀ (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (apos _) (norm_nonneg _))))
      (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (tpos _) (sq_nonneg _))))
  constructor
  · apply (integral_pos_iff_support_of_nonneg (fun z => (pos z).le) hi).mpr
    have s : Function.support f=univ := eq_univ_of_forall (fun z => (pos z).ne')
    rw [s,←univ_prod_univ,Measure.prod_prod,measure_univ (μ:=chord),mul_one]
    exact mass.bot_lt
  · have step (z : ℝ×ℝ) : (v*exp (-(a z.1*‖P‖))) • mark (τ z.1) u (0+z.2 • P) =
        (v*f z) • u.val := by
      simp only [mark,zero_add,real_inner_smul_left,trans,mul_zero,zero_mul,zero_smul,sub_zero,smul_smul,f]
      rw [mul_assoc]
    unfold projected
    simp_rw [step]
    rw [integral_smul_const,integral_const_mul]

/-- Square of the actual spin transition from the filled rest band to
its orthogonal band, for an arbitrary spatial vector coefficient. -/
def transitionSquare (x : Three) : ℝ :=
  let A := diracSlash (thinSpatialPoint 0 x)
  let B := projector massAxis
  ((B*A*(1-B)*A).trace).re

theorem transition_square (x : Three) : transitionSquare x=2*‖x‖^2 := by
  let K := thinSpatialPoint 0 x
  let A := diracSlash K
  let D := diracSlash massAxis
  let B := projector massAxis
  have ortho : inner ℝ massAxis K=0 := by simp [massAxis,K,thinSpatialPoint,EuclideanSpace.inner_single_left]
  have anti : D*A+A*D=0 := by simpa only [D,A,ortho,mul_zero,Complex.ofReal_zero,zero_smul] using wilson_slash_anticommutator massAxis K
  have turn : A*D = -(D*A) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact anti)
  have idB : B*B=B := projector_idempotent _ (by simp [massAxis])
  have swap : A*(1-B)=B*A := by
    dsimp [B,projector]
    rw [mul_sub,mul_one,mul_smul_comm,mul_sub,mul_one,smul_mul_assoc,sub_mul,one_mul,turn]
    module
  have hK := thinSpatialPoint_norm_sq 0 x
  have sq : A*A=((‖x‖^2:ℝ):ℂ) • (1:DiracMatrix) := by simpa only [A,K,zero_pow (by decide : (2:ℕ)≠0),zero_add,hK] using diracSlash_sq K
  change ((B*A*(1-B)*A).trace).re=_
  rw [mul_assoc B A (1-B),swap,←mul_assoc B B A,idB,mul_assoc,sq,mul_smul_comm,mul_one,
    Matrix.trace_smul,show B.trace=2 from projector_trace _,smul_eq_mul]
  rw [show (2:ℂ)=((2:ℝ):ℂ) from rfl,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

/-- Both the single zero relative box mode and a whole ball of continuum
relative momenta have strictly positive squared transition at every external
transfer. The momentum-independent onsite pair energy can therefore carry
optical weight outside the forward cone. -/
theorem positive_projected_band (μ : Measure ℝ) [IsFiniteMeasure μ] (mass : μ univ≠0)
    {a τ : ℝ→ℝ} (ha : Measurable a) (hτ : Measurable τ) (apos : ∀ r,0≤a r) (tpos : ∀ r,0≤τ r)
    {v : ℝ} (hv : v≠0) (u : UnitVector Three) (P : Three) (trans : inner ℝ P u.val=0) :
    let W := fun k => transitionSquare (projected μ a τ v u P k)
    0<W 0 ∧ ∃ δ : ℝ, 0<δ ∧ 0 < ∫ k in Metric.ball (0:Three) δ,W k := by
  intro W
  have c := continuous_projected μ ha hτ apos tpos v u P
  have z := projected_zero μ mass ha hτ apos tpos v u P trans
  have cw : Continuous W := by simp only [W,transition_square]; fun_prop
  have w0 : 0<W 0 := by
    rw [show W 0=2*‖projected μ a τ v u P 0‖^2 from transition_square _,z.2,norm_smul,u.property,mul_one]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hv z.1.ne')))
  have neigh := cw.continuousAt.eventually (Ioi_mem_nhds w0)
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp neigh
  refine ⟨w0,δ,hδ,?_⟩
  have hi : IntegrableOn W (Metric.ball 0 δ) := (cw.continuousOn.integrableOn_compact (isCompact_closedBall (0:Three) δ)).mono_set Metric.ball_subset_closedBall
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).mpr
  · have eq : Function.support W ∩ Metric.ball 0 δ = Metric.ball 0 δ := inter_eq_right.mpr fun k hk => (ball hk).ne'
    rw [eq]
    exact Metric.measure_ball_pos volume 0 hδ
  · exact .of_forall (fun k => by rw [show W k = _ from transition_square _]; positivity)

end UV.OpticalCurrentCone
