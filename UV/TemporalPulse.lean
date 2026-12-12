import UV.MeasuredFinishCharged
import Mathlib.Analysis.Calculus.LHopital

noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real LocalLaws SectorPlane Filter
open scoped RealInnerProductSpace Topology

/-- The temporal entry of the Euclidean transverse tensor in a fixed plane.
The spatial vector lies in the orthogonal complement of the unit time axis. -/
theorem temporal_entry {a s : ℝ} {p : ℕ} (ha : 0<a) (hp : 0<p) (hs : 0<s)
    (e ω : ℝ) (n : UnitVector ScalarMomentum) (k : ScalarMomentum)
    (hk : k ≠ 0) (hn : ⟪n.val,k⟫ = 0)
    (u : UnitVector ScalarMomentum) (hu : ⟪u.val,ω • n.val + k⟫ = 0) :
    let Q := ω • n.val + k
    (‖Q‖^2 * ⟪n.val,n.val⟫ - ⟪n.val,Q⟫^2) *
      (∫ t in Ioi (0:ℝ), e^2*heatWeight a p t * exp (-(s*t))/t *
        (t * portalActionHeat 0 1 t Q u / (portalEuclidean 1 (‖Q‖^2))^2)) =
      ‖k‖^2 * recordResponse s e a p (ω^2+‖k‖^2) := by
  dsimp only
  have nn : ‖n.val‖ = 1 := n.property
  have he : ‖ω • n.val + k‖^2 = ω^2+‖k‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_left,hn,norm_smul,nn,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have hq : ω • n.val + k ≠ 0 := by
    intro h
    rw [h,norm_zero] at he
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hk)]
  rw [measured_maxwell ha hp hs e _ hq u hu,he,inner_add_right,real_inner_smul_right,
    hn,real_inner_self_eq_norm_sq,nn]
  ring

def pulse (K : ℝ → ℝ) (x : ℝ) := K (2*x)-2*K (3*x)+K (4*x)

theorem pulse_limit (K D : ℝ → ℝ) {c : ℝ} (h : ∀ t, HasDerivAt K (D t) t)
    (hD : HasDerivAt D c 0) :
    Tendsto (fun x => pulse K x / x^2) (𝓝[≠] 0) (𝓝 c) := by
  let G := fun x => D (2*x)*2-2*(D (3*x)*3)+D (4*x)*4
  have d (b x : ℝ) : HasDerivAt (fun t => K (b*t)) (D (b*x)*b) x := by
    simpa [Function.comp_def] using (h (b*x)).comp x ((hasDerivAt_id' x).const_mul b)
  have dg (b : ℝ) : HasDerivAt (fun t => D (b*t)) (c*b) 0 := by
    have hd : HasDerivAt D c (b*0) := by simpa using hD
    simpa [Function.comp_def] using hd.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul b)
  have hG : HasDerivAt G (2*c) 0 := by
    convert (((dg 2).mul_const 2).sub (((dg 3).mul_const 3).const_mul 2)).add
      ((dg 4).mul_const 4) using 1
    ring
  have dp (x : ℝ) : HasDerivAt (pulse K) (G x) x :=
    ((d 2 x).sub ((d 3 x).const_mul 2)).add (d 4 x)
  have h0 : pulse K 0 = 0 := by simp [pulse]; ring
  have g0 : G 0 = 0 := by simp [G]; ring
  have ne : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 := self_mem_nhdsWithin
  have ratio : Tendsto (fun x => G x / (2*x)) (𝓝[≠] 0) (𝓝 c) := by
    have ht := hG.tendsto_slope_zero.div_const 2
    simp only [zero_add,g0,sub_zero,smul_eq_mul,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at ht
    apply ht.congr'
    filter_upwards [ne] with x hx
    field_simp
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall dp) (Eventually.of_forall fun x => ?_)
    (ne.mono fun _ hx => mul_ne_zero two_ne_zero hx) ?_ ?_ ratio
  · simpa using hasDerivAt_pow 2 x
  · simpa only [ContinuousWithinAt,h0] using (dp 0).continuousAt.continuousWithinAt (s:={0}ᶜ)
  · simpa only [ContinuousWithinAt,zero_pow (by decide : (2:ℕ) ≠ 0)] using (continuous_pow 2).continuousWithinAt (x:=(0:ℝ)) (s:={0}ᶜ)

theorem pulse_negative (K D : ℝ → ℝ) {c : ℝ} (h : ∀ t, HasDerivAt K (D t) t)
    (hD : HasDerivAt D c 0) (hc : c<0) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), pulse K x < 0 := by
  have t := (pulse_limit K D h hD).mono_left (nhdsGT_le_nhdsNE _)
  filter_upwards [t.eventually (gt_mem_nhds hc),self_mem_nhdsWithin] with x hx hx'
  have : 0<x := hx'
  simpa using (div_lt_iff₀ (by positivity : 0<x^2)).mp hx

/-- Include the frequency normalization in the positive spectral weight μ. -/
def temporalCos (μ : Measure ℝ) (t : ℝ) := ∫ w, cos (t*w) ∂μ

theorem temporal_derivatives (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : Integrable (fun w : ℝ => w^2) μ) (t : ℝ) :
    HasDerivAt (temporalCos μ) (∫ w, -w*sin (t*w) ∂μ) t ∧
    HasDerivAt (fun z => ∫ w, -w*sin (z*w) ∂μ) (∫ w, -(w^2)*cos (t*w) ∂μ) t := by
  let F := fun t w : ℝ => cos (t*w)
  let G := fun t w : ℝ => -w*sin (t*w)
  let H := fun t w : ℝ => -(w^2)*cos (t*w)
  have iF : Integrable (F t) μ := by
    apply (integrable_const 1).mono' (by unfold F; fun_prop)
    exact Eventually.of_forall fun w => (norm_eq_abs _).trans_le (abs_cos_le_one _)
  have iw : Integrable (fun w : ℝ => |w|) μ := by
    apply ((integrable_const 1).add hi).mono' (by fun_prop)
    filter_upwards with w
    rw [norm_eq_abs, abs_abs]
    change |w| ≤ 1 + w^2
    nlinarith [sq_abs w,sq_nonneg (|w|-1)]
  have dG (w z : ℝ) : ‖G z w‖ ≤ |w| := by
    unfold G
    rw [norm_eq_abs,abs_mul,abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=G)
    (x₀:=t) zero_lt_one (Eventually.of_forall fun _ => by unfold F; fun_prop) iF
    (by unfold G; fun_prop) (Eventually.of_forall fun w z _ => dG w z) iw
    (Eventually.of_forall fun w z _ => by
      convert ((hasDerivAt_id' z).mul_const w).cos using 1
      unfold G; ring)
  refine ⟨h.2,?_⟩
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=G) (F':=H)
    (x₀:=t) zero_lt_one (Eventually.of_forall fun _ => by unfold G; fun_prop) h.1
    (by unfold H; fun_prop) ?_ hi ?_).2
  · filter_upwards with w
    intro z _
    unfold H
    rw [norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_cos_le_one _)
  · filter_upwards with w
    intro z _
    convert (((hasDerivAt_id' z).mul_const w).sin).const_mul (-w) using 1
    unfold H; ring

theorem temporal_obstruction (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : Integrable (fun w : ℝ => w^2) μ) (hm : 0 < μ {w : ℝ | w ≠ 0}) :
    Tendsto (fun x => pulse (temporalCos μ) x / x^2) (𝓝[≠] 0) (𝓝 (-(∫ w, w^2 ∂μ))) ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ), pulse (temporalCos μ) x < 0 := by
  have d := fun t => (temporal_derivatives μ hi t).1
  have dd := (temporal_derivatives μ hi 0).2
  simp only [zero_mul,cos_zero,mul_one,integral_neg] at dd
  have hp : 0 < ∫ w, w^2 ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun w => sq_nonneg w) hi).mpr
      (lt_of_lt_of_le hm (measure_mono fun w hw => pow_ne_zero 2 hw))
  exact ⟨pulse_limit _ _ d dd,pulse_negative _ _ d dd (neg_lt_zero.mpr hp)⟩
end UV.MeasuredFinish
