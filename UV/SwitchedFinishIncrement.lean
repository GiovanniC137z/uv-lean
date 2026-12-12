import UV.SwitchedFinishMoment
/-! Measurable squared increments standardized by the elapsed time,
with a bound independent of both endpoints at every finite moment. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal NNReal Topology
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
private abbrev u := neutralEigenfunction neutralFrequency
private abbrev E := neutralFrequency^2
private abbrev G := complexNeutralGreen
private abbrev P := neutralFriedrichsHeat

open private paired_exp from UV.SwitchedFinishMoment
open private Z from UV.NeutralTipHeatIncrement
open private node_approx block_span from UV.ClosedFinishLag
open private UV.SeamAngular.node UV.SeamAngular.node_mem from UV.ContinueSeamClockLimit
private abbrev node := UV.SeamAngular.node

variable {T:ℝ}

private theorem exponential_bound (hT:0<T) {s t a:ℝ} (hs:s∈Icc 0 T) (ht:t∈Icc 0 T)
    (lt:s<t) (ha:0<a) :
    (∫ p,exp (a*|p.val t-p.val s|) ∂neutralContinuousRadialLaw hT) ≤
      exp ((t-s)*E)/Z*(2*(exp ((t-s)*(9*a^2))*(2*∫ r,u r^2 ∂radialMeasure))) := by
  letI := neutral_continuous_radial_probability hT
  obtain ⟨j,hj,d⟩ := node_approx hT hs
  obtain ⟨i,hi,b⟩ := node_approx hT ht
  let x n:=node T n (j n)
  let y n:=node T n (i n)
  let f := fun n (p:RadialHistory T) => exp (a*|p.val (y n)-p.val (x n)|)
  have c (v):Continuous (fun p:RadialHistory T=>p.val v) :=
    (continuous_eval_const _).comp continuous_subtype_val
  have l : Tendsto (fun n=>∫ p,f n p ∂neutralContinuousRadialLaw hT) atTop
      (𝓝 (∫ p,exp (a*|p.val t-p.val s|) ∂neutralContinuousRadialLaw hT)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>exp a)
    · intro n;unfold f;fun_prop
    · exact integrable_const _
    · intro n
      filter_upwards [neutral_continuous_radial_wall hT] with p wall
      have hx := UV.SeamAngular.node_mem hT (hj n)
      have hy := UV.SeamAngular.node_mem hT (hi n)
      unfold f
      rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
      apply mul_le_of_le_one_right ha.le
      rw [abs_le]
      unfold x y node
      constructor <;> linarith [p.property _ hx,p.property _ hy,wall _ hx,wall _ hy]
    · exact .of_forall fun p=>((((p.val.continuous.tendsto _).comp b).sub
        ((p.val.continuous.tendsto _).comp d)).abs.const_mul a).rexp
  let B := 2*∫ r,u r^2 ∂radialMeasure
  let g (z:ℝ) := exp (z*E)/Z*(2*(exp (z*(9*a^2))*B))
  apply le_of_tendsto_of_tendsto l (((show Continuous g by unfold g;fun_prop).tendsto _).comp (b.sub d))
  filter_upwards [(b.sub d).eventually_const_lt (sub_pos.mpr lt)] with n hn
  have idx : i n<j n := by
    by_contra! h
    have ge : node T n (i n)≤node T n (j n) := by unfold node UV.SeamAngular.node;gcongr
    exact (not_lt_of_ge ge) (sub_pos.mp hn)
  have cap := paired_exp hn ha
  rw [←block_span hT idx (hj n)] at cap
  dsimp only at cap
  rw [
    integral_map (((c (x n)).prodMk (c (y n))).measurable.aemeasurable) (by fun_prop)] at cap
  exact cap

def radialRatio (s t:ℝ) (p:RadialHistory T) := (p.val t-p.val s)^2 / |t-s|

theorem radial_ratio_meas : Measurable (fun q : (ℝ×ℝ) × RadialHistory T => radialRatio q.1.1 q.1.2 q.2) := by
  have c : Continuous (fun p:RadialHistory T × ℝ => p.1.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact (((c.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).sub
    (c.measurable.comp (measurable_snd.prodMk measurable_fst.fst))).pow_const 2).div
      ((measurable_fst.snd.sub measurable_fst.fst).abs)

theorem radial_ratio_nonneg (s t:ℝ) (p:RadialHistory T) : 0≤radialRatio s t p := by unfold radialRatio;positivity

theorem radial_ratio_symm (s t:ℝ) (p:RadialHistory T) : radialRatio s t p=radialRatio t s p := by
  rw [radialRatio,radialRatio,sub_sq_comm,abs_sub_comm]

theorem neutral_increment_moments (hT:0<T) (n:ℕ) : ∃ C:ℝ,0≤C ∧
    ∀ s∈Icc 0 T,∀ t∈Icc 0 T,
      Integrable (fun p=>radialRatio s t p^n) (neutralContinuousRadialLaw hT) ∧
      (∫ p,radialRatio s t p^n ∂neutralContinuousRadialLaw hT)≤C := by
  let μ := neutralContinuousRadialLaw hT
  letI := neutral_continuous_radial_probability hT
  let B := 2*∫ r,u r^2 ∂radialMeasure
  have nb : 0≤B := mul_nonneg zero_le_two (integral_nonneg fun _=>sq_nonneg _)
  let D := exp (T*E)/Z*(2*(exp 9*B)) * ((2*n).factorial:ℝ)
  have nd : 0≤D := by unfold D Z;positivity
  refine ⟨D+1,by positivity,?_⟩
  intro s hs t ht
  wlog st : s≤t generalizing s t
  · simp_rw [radial_ratio_symm s t]
    exact this t ht s hs (le_of_not_ge st)
  rcases st.eq_or_lt with rfl|lt
  · have nz : (0:ℝ)^n≤1 := pow_le_one₀ le_rfl zero_le_one
    simp only [radialRatio,sub_self,abs_zero,div_zero]
    refine ⟨integrable_const _,?_⟩
    simpa using (nz.trans (show 1≤D+1 by linarith))
  let a := (sqrt (t-s))⁻¹
  have pos := sub_pos.mpr lt
  have ha : 0<a := inv_pos.mpr (sqrt_pos.mpr pos)
  let f := fun p:RadialHistory T=>exp (a*|p.val t-p.val s|)
  have i : Integrable f μ := by
    apply Integrable.of_bound (C:=exp a) (by unfold f;fun_prop)
    filter_upwards [neutral_continuous_radial_wall hT] with p wall
    unfold f
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    apply mul_le_of_le_one_right ha.le
    rw [abs_le]
    constructor <;> linarith [wall _ hs,wall _ ht,p.property _ hs,p.property _ ht]
  have bound (p:RadialHistory T) : ‖radialRatio s t p^n‖ ≤ f p*((2*n).factorial:ℝ) := by
    have h := pow_div_factorial_le_exp (a*|p.val t-p.val s|) (by positivity) (2*n)
    rw [div_le_iff₀ (by positivity),pow_mul,mul_pow,sq_abs] at h
    rw [Real.norm_of_nonneg (pow_nonneg (radial_ratio_nonneg ..) _),radialRatio,
      abs_of_pos pos,div_eq_inv_mul,←sq_sqrt pos.le,←inv_pow]
    exact h
  have ii := (i.mul_const ((2*n).factorial:ℝ)).mono'
    (((radial_ratio_meas (T:=T)).comp (measurable_prodMk_left (x:=(s,t)))).pow_const n
      |>.aestronglyMeasurable) (.of_forall bound)
  refine ⟨ii,(integral_mono ii (i.mul_const ((2*n).factorial:ℝ))
    (fun p=>(le_abs_self _).trans (bound p))).trans ?_⟩
  rw [integral_mul_const]
  have cap := exponential_bound hT hs ht lt ha
  rw [show (t-s)*(9*a^2)=9 by unfold a;rw [inv_pow,sq_sqrt pos.le];field_simp] at cap
  apply le_trans _ (le_add_of_nonneg_right (zero_le_one (α:=ℝ)))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply cap.trans
  apply mul_le_mul_of_nonneg_right _ (by change 0≤2*(exp 9*B);positivity)
  apply div_le_div_of_nonneg_right _ (by unfold Z;positivity)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((sub_le_self _ hs.1).trans ht.2) (sq_nonneg _))

end UV.OpticalPairVolume
