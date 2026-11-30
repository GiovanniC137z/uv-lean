import UV.InvariantMassResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The scalar trace majorant in the spectator square-root representation. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane
open scoped Topology
namespace UV.InvariantMass

private theorem square_root_integral {a : ℝ} (ha : 0<a) :
    let f := fun t : ℝ => sqrt t/(a+t)^2
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t)=π/(2*sqrt a) := by
  intro f
  let s := sqrt a
  have hs : 0<s := sqrt_pos.mpr ha
  let F := fun t : ℝ => arctan (sqrt t/s)/s-sqrt t/(a+t)
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    exact ((continuous_arctan.comp (continuous_sqrt.div_const s)).div_const s).continuousAt.sub
      (continuous_sqrt.continuousAt.div (continuous_const.add continuous_id).continuousAt (by simpa using ha.ne'))
  have hd (t : ℝ) (ht : t∈Ioi 0) : HasDerivAt F (f t) t := by
    have ht' : 0<t := ht
    have hrt := hasDerivAt_sqrt ht'.ne'
    have h := (((hrt.div_const s).arctan).div_const s).sub
      (hrt.div ((hasDerivAt_id t).const_add a) (by dsimp; positivity))
    convert h using 1
    dsimp [f]
    have hsa : s^2=a := sq_sqrt ha.le
    have hst : (sqrt t)^2=t := sq_sqrt ht'.le
    have hv := sqrt_pos.mpr ht'
    generalize he : sqrt t = v at hv hst ⊢
    rw [←hsa,←hst]
    have hd' : s^2+v^2≠0 := by positivity
    field_simp [hs.ne',hv.ne',hd']
    ring
  have htop : Tendsto sqrt atTop atTop := by
    rw [show sqrt = (fun x : ℝ => x^(1/2:ℝ)) from funext sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  have hsmall : Tendsto (fun t : ℝ => sqrt t/(a+t)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp htop)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using div_nonneg (sqrt_nonneg _) (by linarith)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      change sqrt t/(a+t) ≤ (sqrt t)⁻¹
      rw [←one_div,div_le_div_iff₀ (add_pos ha ht) (sqrt_pos.mpr ht)]
      nlinarith [sq_sqrt ht.le]
  have ht : Tendsto F atTop (𝓝 (π/(2*s))) := by
    have h := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (htop.atTop_div_const hs)).div_const s
    convert h.sub hsmall using 1
    ring
  have hn (t : ℝ) (_ : t∈Ioi 0) : 0≤f t := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn ht,?_⟩
  simpa only [F,sqrt_zero,zero_div,arctan_zero,sub_zero] using integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn ht

/-- Trace bound on the positive rank-one integrand appearing in the
difference of square roots, before multiplication by the spectator energy. -/
theorem spectator_trace_bound (P : Measure Channels) [IsProbabilityMeasure P] (J : RestChart)
    {m g : ℝ} (hm : 0<m) (hg : 0≤g) (q : Spatial) :
    let R := fun t x => (massSq J m x+‖q‖^2+t)⁻¹
    let D := fun t => (g/π)*sqrt t*(∫ x, (R t x)^2 ∂P)/(1+g*(∫ x, R t x ∂P))
    IntegrableOn D (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), D t)≤g/(2*sqrt (4*m^2+‖q‖^2)) := by
  intro R D
  let a := 4*m^2+‖q‖^2
  have ha : 0<a := by dsimp [a]; positivity
  have hle (t : ℝ) (ht : 0<t) (x) : 0≤R t x ∧ R t x ≤ (a+t)⁻¹ := by
    have hb := mass_gap J hm x
    constructor
    · exact inv_nonneg.mpr (by nlinarith [sq_nonneg ‖q‖])
    · apply inv_anti₀ (add_pos ha ht); dsimp [a]; linarith
  have hme : Measurable (Function.uncurry R) :=
    ((((mass_measurable J m).comp measurable_snd).add_const _).add measurable_fst).inv
  have hmR := hme.stronglyMeasurable.integral_prod_right' (ν := P)
  have hmQ := (hme.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := P)
  have hmD : Measurable D := (((continuous_sqrt.measurable.const_mul _).mul hmQ.measurable).div
    ((hmR.measurable.const_mul _).const_add _))
  let M := fun t : ℝ => g/π*(sqrt t/(a+t)^2)
  have hM : IntegrableOn M (Ioi 0) := (square_root_integral ha).1.const_mul _
  have hbd (t : ℝ) (ht : 0<t) : ‖D t‖≤M t := by
    have hrp : 0≤∫ x, R t x ∂P := integral_nonneg (μ := P) fun x => (hle t ht x).1
    have hqp : 0≤∫ x, (R t x)^2 ∂P := integral_nonneg (μ := P) fun x => sq_nonneg (R t x)
    have hsq (x) : R t x^2 ≤ ((a+t)⁻¹)^2 := pow_le_pow_left₀ (hle t ht x).1 (hle t ht x).2 _
    have hQi : Integrable (fun x => R t x^2) P := Integrable.of_bound
      ((hme.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable _
      (ae_of_all _ (fun x => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hsq x)))
    have hb : (∫ x, (R t x)^2 ∂P) ≤ ((a+t)⁻¹)^2 := by simpa using integral_mono hQi (integrable_const (μ := P) _) hsq
    have hd : 1≤1+g*(∫ x,R t x ∂P) := by linarith [mul_nonneg hg hrp]
    let b := (g/π)*sqrt t
    have hp : 0≤b := mul_nonneg (div_nonneg hg pi_pos.le) (sqrt_nonneg _)
    change ‖b*(∫ x, (R t x)^2 ∂P)/(1+g*(∫ x,R t x ∂P))‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hp hqp) (by linarith))]
    apply (div_le_self (mul_nonneg hp hqp) hd).trans
    apply (mul_le_mul_of_nonneg_left hb hp).trans_eq
    dsimp [b,M]; rw [inv_pow]; ring
  have hi := hM.mono' hmD.aestronglyMeasurable (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht => hbd t ht)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), M t := setIntegral_mono_on hi hM measurableSet_Ioi fun t ht => (le_abs_self _).trans (hbd t ht)
    _ = _ := by unfold M; rw [integral_const_mul,(square_root_integral ha).2]; field_simp [pi_ne_zero]; ring

theorem spectator_recoil_uniform {m m₃ g : ℝ} (hm : 0<m) (hs : 0<m₃) (hg : 0≤g) (q : Spatial) :
    (2*sqrt (m₃^2+‖q‖^2))*(g/(2*sqrt (4*m^2+‖q‖^2))) ≤ g*(1+m₃/(2*m)) := by
  let a := sqrt (4*m^2+‖q‖^2)
  have hpos : 0<a := sqrt_pos.mpr (by positivity)
  have h1 : 2*m≤a := (le_sqrt (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg ‖q‖])
  have h2 : ‖q‖≤a := (le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg m])
  have h3 : sqrt (m₃^2+‖q‖^2) ≤ m₃+‖q‖ := (sqrt_le_sqrt (show m₃^2+‖q‖^2 ≤ (m₃+‖q‖)^2 by
    nlinarith [mul_nonneg hs.le (norm_nonneg q)])).trans_eq (sqrt_sq (by positivity))
  have h4 : m₃≤(m₃/(2*m))*a := by
    calc
      _ = (m₃/(2*m))*(2*m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 := h3.trans (add_le_add h4 h2)
  have hb : sqrt (m₃^2+‖q‖^2)/a ≤ 1+m₃/(2*m) := (div_le_iff₀ hpos).mpr (by linarith)
  exact (show (2*sqrt (m₃^2+‖q‖^2))*(g/(2*a))=g*(sqrt (m₃^2+‖q‖^2)/a) by ring).le.trans
    (mul_le_mul_of_nonneg_left hb hg)

end UV.InvariantMass
