import UV.PauliCutTwist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The threshold singularity of the mass derivative is integrable.
A positive scale suppresses the actual normalized two-record A4 weight
strictly, giving a strict deficit in the manuscript's weighted cut. -/
noncomputable section
namespace UV.PauliCut
open MeasureTheory Real Metric ProbabilityTheory Set
open scoped ENNReal Topology Interval
open RestShell

private theorem positive_ball_integral {f : BallSpace → ℝ} (cf : Continuous f)
    (hf : Integrable f shell) (h : ∀ y,0≤f y) {y : BallSpace} (hy : y∈ball 0 1) (pos : 0<f y) :
    0<∫ y,f y ∂shell := by
  let V := ball (0:BallSpace) 1 ∩ {x | 0<f x}
  have op : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const cf)
  have nonempty : V.Nonempty := ⟨y,hy,pos⟩
  have prob : 0<shell V := by
    change 0<wilsonBallMeasure (Fin 248) V
    rw [wilsonBallMeasure,cond_apply' op.measurableSet,inter_eq_right.mpr (show V⊆ball 0 1 from inter_subset_left)]
    exact (mul_ne_zero (ENNReal.inv_ne_zero.mpr measure_ball_ne_top) (op.measure_pos volume nonempty).ne').bot_lt
  exact (integral_pos_iff_support_of_nonneg h hf).mpr
    (prob.trans_le (measure_mono (fun x hx => show f x≠0 from hx.2.ne')))

theorem strict_ball_mark {r : ℝ} (hr : 0<r) : |DiracTransfer.ballMark r|<1 := by
  let g := fun y : BallSpace => Real.cos (r*y 0)
  have c : Continuous g := by unfold g; fun_prop
  have ig : Integrable g shell := (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  let t := 1/(2*(1+r))
  let y : BallSpace := EuclideanSpace.single 0 t
  have ht : 0<t := by dsimp [t]; positivity
  have lt : t<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hy : y∈ball 0 1 := by simpa [y,mem_ball,EuclideanSpace.norm_single,Real.norm_of_nonneg ht.le] using lt
  have small : r*t<1 := by
    dsimp [t]; rw [mul_one_div]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have csmall : g y<1 := by
    change Real.cos (r*EuclideanSpace.single (0:Fin 248) t 0)<1
    simp only [EuclideanSpace.single_apply]
    simpa using Real.strictAntiOn_cos (show 0∈Icc 0 π from ⟨le_rfl,Real.pi_pos.le⟩)
      ⟨(mul_pos hr ht).le,(small.trans (show 1<π by linarith [Real.pi_gt_three])).le⟩ (mul_pos hr ht)
  have upper := positive_ball_integral (continuous_const.sub c) ((integrable_const (1:ℝ)).sub ig)
    (fun z => sub_nonneg.mpr (Real.cos_le_one _)) hy (sub_pos.mpr csmall)
  have lower := positive_ball_integral (continuous_const.add c) ((integrable_const (1:ℝ)).add ig)
    (fun z => by dsimp [g]; linarith [Real.neg_one_le_cos (r*z 0)])
    (mem_ball_self (by norm_num : (0:ℝ)<1) : (0:BallSpace)∈ball 0 1) (by simp [g])
  rw [integral_sub (integrable_const _ ) ig,integral_const] at upper
  rw [integral_add (integrable_const _ ) ig,integral_const] at lower
  simp only [measureReal_univ_eq_one,one_smul] at upper lower
  rw [DiracTransfer.ballMark,normal_shell_axis_cosine]
  exact abs_lt.mpr ⟨by change -1<∫ y,g y ∂shell; linarith,
    by change (∫ y,g y ∂shell)<1; linarith⟩

def pairedWeight (L v : ℝ) := (DiracTransfer.ballMark (L*sqrt v))^2

theorem paired_weight_continuous (L : ℝ) : Continuous (pairedWeight L) := by
  have repr (x : ℝ) : DiracTransfer.ballMark x=(cosineLaw x).re := by rw [cosineLaw_real,Complex.ofReal_re]
  unfold pairedWeight
  simp_rw [repr]
  have c := cosineLaw_entire.continuous
  fun_prop

def massLoss (m E : ℝ) (f k : ℂ) (v : ℝ) :=
  massForm (E^2/m^2) (beta m E v) f k / (16*π^2*E^2*beta m E v)

/-- Unit weight recovers precisely the open mass-atom density. The true
two-record characteristic gives strictly less on every open pair shell. -/
theorem paired_cut_deficit {m E L : ℝ} (hm : 0<m) (hE : m<E) (hL : 0<L)
    {f k : ℂ} (nonzero : f≠0 ∨ k≠0) :
    let U := E^2-m^2
    let g := massLoss m E f k
    IntervalIntegrable g volume 0 U ∧
    IntervalIntegrable (fun v => pairedWeight L v*g v) volume 0 U ∧
    (∫ v in 0..U,g v)=twistedCut m E 0 f k ∧
    (∫ v in 0..U,pairedWeight L v*g v)<twistedCut m E 0 f k := by
  intro U g
  have ep := hm.trans hE
  have u : 0<U := sub_pos.mpr ((sq_lt_sq₀ hm.le ep.le).mpr hE)
  let F := fun v => -cutPolynomial (E^2/m^2) (beta m E v) f k
  have cF : Continuous F := by unfold F cutPolynomial beta; fun_prop
  have dF (v : ℝ) (hv : v∈Ioo 0 U) : HasDerivAt F (g v) v := by
    have cut : m^2+v<E^2 := by linarith only [show v<E^2-m^2 from hv.2]
    simpa only [F,g,massLoss,neg_div,neg_neg] using (cutPolynomial_derivative ep cut f k).neg
  have pos (v : ℝ) (hv : v∈Ioo 0 U) : 0<g v := by
    have cut : m^2+v<E^2 := by linarith only [show v<E^2-m^2 from hv.2]
    have bp : 0<beta m E v := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr cut))
    exact div_pos (massForm_strict hm ep hv.1 cut nonzero) (by positivity)
  have ig : IntervalIntegrable g volume 0 U := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg cF.continuousOn
    · simpa [min_eq_left u.le,max_eq_right u.le] using dF
    · simpa [min_eq_left u.le,max_eq_right u.le] using fun v hv => (pos v hv).le
  have prod := ig.continuousOn_mul (paired_weight_continuous L).continuousOn
  have total := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.le cF.continuousOn dF ig
  have Fend : F U=0 := by
    have h : m^2+U=E^2 := by dsimp [U]; ring
    simp [F,cutPolynomial,beta,h,ep.ne']
  have start := twisted_cut hm ep (le_rfl : (0:ℝ)≤0) (by linarith only [show 0<E^2-m^2 from u]) f k
  rw [Fend,zero_sub,show -F 0=cutPolynomial (E^2/m^2) (beta m E 0) f k by simp [F],←start] at total
  refine ⟨ig,prod,total,?_⟩
  rw [←total]
  have strict (v : ℝ) (hv : v∈Ioo 0 U) : pairedWeight L v*g v<g v := by
    apply mul_lt_of_lt_one_left (pos v hv)
    exact (sq_lt_one_iff_abs_lt_one _).mpr (strict_ball_mark (mul_pos hL (sqrt_pos.mpr hv.1)))
  have inside : ∀ᵐ v ∂volume.restrict (Ioc 0 U), v∈Ioo 0 U := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOf_lt_ne_zero u.le prod ig
    (inside.mono fun v hv => (strict v hv).le)
  have mass : 0<volume.restrict (Ioc 0 U) (Ioo 0 U) := by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioc_self,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact (mass.trans_le (measure_mono strict)).ne'

end UV.PauliCut
