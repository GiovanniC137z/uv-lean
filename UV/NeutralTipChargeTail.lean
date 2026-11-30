import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Radial scaling of the neutral one-hop charge tail. The electron charge
parameter is squared in the manuscript; the threshold variable below is the
positive variable dual to this squared charge. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UV.NeutralTipCharge

/-- Layer-cake evaluation with the quartic radial density, including the full
factor of five and the normalization of the rescaled Wilson variance. -/
theorem quartic_tail_constant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) :
    (∫ v in Ioi (0:ℝ), v^4 * μ.real {ω | 16 * π * sqrt v < Y ω}) =
      (∫ ω, Y ω ^ 10 ∂μ) / (5 * (16*π)^10) := by
  let a : ℝ := 16*π
  have ha : 0<a := by dsimp [a]; positivity
  let f (ω : Ω) := (Y ω/a)^2
  have eq := lintegral_comp_eq_lintegral_meas_lt_mul (f := f) (g := fun t : ℝ => t^4) μ
    (Eventually.of_forall fun ω => sq_nonneg _) (by dsimp [f]; fun_prop)
    (fun t _ => (continuous_id.pow 4).intervalIntegrable ..)
    (Eventually.of_forall fun t => by positivity)
  have hc (ω : Ω) : (∫ t in 0..f ω, t^4) = Y ω^10/(5*a^10) := by
    rw [integral_pow]
    dsimp [f]
    norm_num
    ring
  simp_rw [hc] at eq
  have tail (v : ℝ) (hv : 0<v) : {ω : Ω | v < f ω} = {ω | a*sqrt v < Y ω} := by
    ext ω
    change v < (Y ω/a)^2 ↔ a*sqrt v < Y ω
    rw [mul_comm a,← lt_div_iff₀ ha]
    constructor
    · intro h
      nlinarith [sq_sqrt hv.le, sqrt_nonneg v, div_nonneg (hY0 ω) ha.le,
        sq_lt_sq₀ (sqrt_nonneg v) (div_nonneg (hY0 ω) ha.le)]
    · intro h
      nlinarith [sq_sqrt hv.le, (sq_lt_sq₀ (sqrt_nonneg v) (div_nonneg (hY0 ω) ha.le)).mpr h]
  have mt : Measurable (fun v : ℝ => μ {ω | v < f ω}) :=
    Antitone.measurable (fun _ _ hij => measure_mono (fun _ h => lt_of_le_of_lt hij h))
  have formula : (∫ v in Ioi (0:ℝ), v^4 * μ.real {ω | v < f ω}) =
      ∫ ω, Y ω^10 / (5*a^10) ∂μ := by
    have mt' : Measurable (fun v : ℝ => μ.real {ω | v < f ω}) := mt.ennreal_toReal
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun v => by positivity))
        (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun ω => by positivity))
        (Measurable.aestronglyMeasurable (by fun_prop)), eq]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro v hv
    dsimp only
    rw [ENNReal.ofReal_mul (by positivity)]
    simp [measureReal_def, mul_comm]
  calc
    _ = ∫ v in Ioi (0:ℝ), v^4 * μ.real {ω | v < f ω} := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      dsimp only
      rw [tail v hv]
    _ = _ := by rw [formula, integral_div]


set_option maxHeartbeats 600000 in
private theorem radial_envelope (B C : ℝ) :
    IntegrableOn (fun v : ℝ => if v ≤ 1 then B*v^4 else B*C/(v^2)) (Ioi 0) := by
  let g (v : ℝ) := if v ≤ 1 then B*v^4 else B*C/(v^2)
  have soft : IntegrableOn g (Ioc 0 1) := by
    have h := ((continuous_const.mul (continuous_id.pow 4)).integrableOn_Icc
      (a := (0:ℝ)) (b := 1) : IntegrableOn (fun v : ℝ => B*v^4) (Icc 0 1))
    exact (h.mono_set Ioc_subset_Icc_self).congr_fun (fun v hv => by simp [g,hv.2]) measurableSet_Ioc
  have hard : IntegrableOn (fun x : ℝ => B*C*x^(-2:ℝ)) (Ioi 1) := (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) zero_lt_one).const_mul (B*C)
  have hard' : IntegrableOn g (Ioi 1) := hard.congr_fun (fun v hv => by
    have hv' : (0:ℝ) < v := zero_lt_one.trans hv
    simp [g,not_le.mpr (mem_Ioi.mp hv), Real.rpow_neg hv'.le,div_eq_mul_inv]) measurableSet_Ioi
  have cover : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext x; simp
  exact cover ▸ (integrableOn_union.mpr ⟨soft, hard'⟩)

/-- The quartic radius supplies ten powers of the tail scale, including its
Jacobian. Here F(r,v) is the conditional probability that the rescaled
variance exceeds √v. The density multiplier ρ can include the indicator of
the physical unit interval. The local conditional tail limit and the
twelfth-moment Markov envelope suffice, without independence of the variance
and the radius. -/
theorem integrated_quartic_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) {ρ₀ B C : ℝ} (hB : 0≤B)
    (hrBound : ∀ r, 0<r → |ρ r| ≤ B)
    (hrTip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (F : ℝ → ℝ → ℝ) (hF : Measurable (Function.uncurry F))
    (hF0 : ∀ r v, 0<r → 0<v → |F r v| ≤ 1)
    (hF12 : ∀ r v, 0<r → 0<v → |F r v| ≤ C/v^6)
    (hTip : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun r => F r v) (𝓝[>] 0) (𝓝 (μ.real {ω | 16*π*sqrt v < Y ω}))) :
    Tendsto (fun x : ℝ => x^10 * ∫ r in Ioi (0:ℝ), r^4 * ρ r * F r (x^2*r))
      atTop (𝓝 (ρ₀ * (∫ ω, Y ω^10 ∂μ) / (5*(16*π)^10))) := by
  let G (x v : ℝ) := v^4 * ρ (v/x^2) * F (v/x^2) v
  let Q (v : ℝ) := μ.real {ω | 16*π*sqrt v < Y ω}
  have hp : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), 0<v := ae_restrict_mem measurableSet_Ioi
  have dct : Tendsto (fun x => ∫ v in Ioi 0, G x v) atTop
      (𝓝 (∫ v in Ioi 0, v^4*ρ₀*Q v)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun v : ℝ => if v ≤ 1 then B*v^4 else B*C/v^2)
    · apply Eventually.of_forall
      intro x
      have m : Measurable (fun v : ℝ => F (v/x^2) v) :=
        hF.comp ((measurable_id.div_const _).prodMk measurable_id)
      dsimp only [G]
      exact (((measurable_id.pow_const 4).mul (hρ.comp (measurable_id.div_const _))).mul m).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      filter_upwards [hp] with v hv
      have hr := div_pos hv (sq_pos_of_pos hx)
      dsimp [G]
      rw [abs_mul,abs_mul, abs_of_nonneg (by positivity : 0 ≤ v^4)]
      by_cases hv1 : v≤1
      · rw [if_pos hv1]
        calc
          _ ≤ v^4*B*1 := mul_le_mul (mul_le_mul_of_nonneg_left (hrBound _ hr) (by positivity))
            (hF0 _ _ hr hv) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [if_neg hv1]
        calc
          _ ≤ v^4*B*(C/v^6) := mul_le_mul (mul_le_mul_of_nonneg_left (hrBound _ hr) (by positivity))
            (hF12 _ _ hr hv) (abs_nonneg _) (by positivity)
          _ = _ := by field_simp
    · exact radial_envelope B C
    · filter_upwards [hp,hTip] with v hv hQ
      have scale : Tendsto (fun x : ℝ => v/x^2) atTop (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · simpa [div_eq_mul_inv] using
            ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).const_mul v
        · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using div_pos hv (sq_pos_of_pos hx)
      exact (((hrTip.comp scale).const_mul (v^4)).mul (hQ.comp scale))
  have ident (x : ℝ) (hx : 0<x) : (∫ v in Ioi 0, G x v) =
      x^10 * ∫ r in Ioi 0, r^4*ρ r*F r (x^2*r) := by
    let k (r : ℝ) := r^4*ρ r*F r (x^2*r)
    have ch := integral_comp_mul_right_Ioi k 0 (b := (x^2)⁻¹) (inv_pos.mpr (sq_pos_of_pos hx))
    have he : ∀ v : ℝ, G x v = x^8*k (v*(x^2)⁻¹) := by
      intro v
      dsimp [G,k]
      rw [show x^2*(v*(x^2)⁻¹)=v by field_simp]
      rw [div_eq_mul_inv]
      field_simp
    simp only [zero_mul,inv_inv,smul_eq_mul] at ch
    simp_rw [he]
    rw [integral_const_mul,ch,←mul_assoc]
    congr 1
    ring
  have eq : (∫ v in Ioi 0, v^4*ρ₀*Q v) =
      ρ₀ * (∫ ω, Y ω^10 ∂μ)/(5*(16*π)^10) := by
    simp_rw [mul_right_comm (_^4) ρ₀, mul_comm _ ρ₀]
    rw [integral_const_mul,quartic_tail_constant μ hY hY0]
    ring
  rw [eq] at dct
  exact dct.congr' ((eventually_gt_atTop (0:ℝ)).mono ident)


set_option maxHeartbeats 300000 in
/-- Tail transfer for the actual joint sampling of a radius and a heat step.
The hypotheses concern only the local rescaled observable and its uniform
twelfth moment. Level sets of the limiting observable can have atoms: the
exceptional thresholds have zero radial Lebesgue measure by Fubini. -/
theorem one_hop_radial_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) {ρ₀ B C : ℝ} (hB : 0≤B)
    (hrBound : ∀ r, 0<r → |ρ r| ≤ B)
    (hrTip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (A : ℝ → Ω → ℝ) (hA : Measurable (Function.uncurry A))
    (hpos : ∀ r, 0<r → ∀ ω, 0 ≤ A r ω)
    (hloc : ∀ᵐ ω ∂μ, Tendsto (fun r => sqrt r * A r ω) (𝓝[>] 0) (𝓝 (Y ω/(16*π))))
    (h12 : ∀ r, 0<r → Integrable (fun ω => (sqrt r*A r ω)^12) μ ∧
      (∫ ω, (sqrt r*A r ω)^12 ∂μ) ≤ C) :
    Tendsto (fun x : ℝ => x^10 * ∫ r in Ioi (0:ℝ), r^4 * ρ r * μ.real {ω | x < A r ω})
      atTop (𝓝 (ρ₀ * (∫ ω, Y ω^10 ∂μ) / (5*(16*π)^10))) := by
  classical
  let a : ℝ := 16*π
  have ha : 0<a := by dsimp [a]; positivity
  let Z (r : ℝ) (ω : Ω) := (sqrt r*A r ω)^2
  let z (ω : Ω) := (Y ω/a)^2
  let F (r v : ℝ) := μ.real {ω | v < Z r ω}
  have mz : Measurable z := by dsimp [z]; fun_prop
  have mZ : Measurable (Function.uncurry Z) := by
    change Measurable (fun p : ℝ × Ω => (sqrt p.1*(Function.uncurry A) p)^2)
    fun_prop
  have mZr (r : ℝ) : Measurable (Z r) := by
    change Measurable ((Function.uncurry Z) ∘ Prod.mk r)
    apply Measurable.comp mZ (measurable_prodMk_left (x := r))
  have mF : Measurable (Function.uncurry F) := by
    let S : Set ((ℝ × ℝ) × Ω) := {p | p.1.2 < Z p.1.1 p.2}
    have ms : MeasurableSet S := by
      change MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.2 < Function.uncurry Z (p.1.1,p.2)}
      apply measurableSet_lt (by fun_prop)
      exact mZ.comp (by fun_prop : Measurable (fun p : (ℝ × ℝ) × Ω => (p.1.1,p.2)))
    change Measurable (fun p : ℝ × ℝ => (μ ((Prod.mk p) ⁻¹' S)).toReal)
    exact (measurable_measure_prodMk_left (ν := μ) ms).ennreal_toReal
  have mark (r v : ℝ) (hr : 0<r) (hv : 0<v) : |F r v| ≤ C/v^6 := by
    rw [abs_of_nonneg (show 0≤F r v from ENNReal.toReal_nonneg)]
    apply (le_div_iff₀ (pow_pos hv 6)).mpr
    obtain ⟨hi,hb⟩ := h12 r hr
    have mt := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun ω : Ω => (by positivity : 0 ≤ (sqrt r*A r ω)^12))) hi (v^6)
    have incl : {ω | v < Z r ω} ⊆ {ω | v^6 ≤ (sqrt r*A r ω)^12} := by
      intro ω hw
      have e := pow_le_pow_left₀ hv.le (le_of_lt hw) 6
      simpa [Z,←pow_mul] using e
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono incl) (pow_nonneg hv.le 6)).trans (mt.trans hb)
  have distinct : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ ω ∂μ, v ≠ z ω := by
    apply (Measure.ae_ae_comm (p := fun v ω => v ≠ z ω)
      (measurableSet_eq_fun measurable_fst (mz.comp measurable_snd)).compl).mpr
    refine Eventually.of_forall fun ω => ?_
    rw [ae_iff]
    simpa only [not_not, Set.setOf_eq_eq_singleton] using
      (measure_singleton (μ := volume.restrict (Ioi (0:ℝ))) (z ω))
  have limit : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun r => F r v) (𝓝[>] 0) (𝓝 (μ.real {ω | 16*π*sqrt v < Y ω})) := by
    filter_upwards [distinct,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with v hne hv
    have ev : {ω | v < z ω} = {ω | 16*π*sqrt v < Y ω} := by
      ext ω
      change v < (Y ω/a)^2 ↔ a*sqrt v < Y ω
      rw [mul_comm a,←lt_div_iff₀ ha,←sq_lt_sq₀ (sqrt_nonneg _) (div_nonneg (hY0 ω) ha.le),sq_sqrt hv.le]
    rw [←ev, ←integral_indicator_one (measurableSet_lt measurable_const mz)]
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun r => {ω | v < Z r ω}.indicator (fun _ => (1:ℝ)))
      (f := {ω | v < z ω}.indicator (fun _ => (1:ℝ))) (l := 𝓝[>] (0:ℝ)) (fun _ => (1:ℝ))
      (Eventually.of_forall fun r => (measurable_const.indicator (measurableSet_lt measurable_const (mZr r))).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun ω => by
        by_cases h : v<Z r ω <;> simp [Set.indicator,h])
      (integrable_const _) (by
        filter_upwards [hne,hloc] with ω hd hω
        have hconv : Tendsto (fun r => Z r ω) (𝓝[>] 0) (𝓝 (z ω)) := hω.pow 2
        rcases lt_or_gt_of_ne hd with hlt | hgt
        · simp only [Set.indicator,Set.mem_setOf_eq,if_pos hlt]
          apply (tendsto_const_nhds (x := (1:ℝ))).congr'
          filter_upwards [hconv.eventually (lt_mem_nhds hlt)] with r hr
          simp [hr]
        · have hnot := not_lt.mpr hgt.le
          simp only [Set.indicator,Set.mem_setOf_eq,if_neg hnot]
          apply (tendsto_const_nhds (x := (0:ℝ))).congr'
          filter_upwards [hconv.eventually (gt_mem_nhds hgt)] with r hr
          simp [not_lt.mpr hr.le])
    exact h.congr (fun r => integral_indicator_one (measurableSet_lt measurable_const (mZr r)))
  have res := integrated_quartic_tail μ hY hY0 hρ hB hrBound hrTip F mF
    (fun r v _ _ => by rw [abs_of_nonneg (show 0≤F r v from ENNReal.toReal_nonneg)]; exact measureReal_le_one)
    mark limit
  apply res.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  congr 2
  change μ.real {ω | x^2*r < (sqrt r*A r ω)^2} = _
  congr 1
  ext ω
  change x^2*r < (sqrt r*A r ω)^2 ↔ x < A r ω
  rw [mul_pow,sq_sqrt hr.le,mul_comm (x^2),mul_lt_mul_iff_right₀ hr]
  exact sq_lt_sq₀ hx.le (hpos r hr ω)


/-- The scalar zero-image contribution to half the equal-time chord variance,
before subtraction of the longitudinal term. The lifted chord has length ℓ. -/
def scalarHalfVariance (r ℓ : ℝ) :=
  let u := ℓ/(2*r)
  (u*arctan u - log (1+u^2)/2)/(4*π^2)

private theorem sqrt_log_tip :
    Tendsto (fun r : ℝ => sqrt r*log r) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.sqrt_eq_rpow,mul_comm] using
    (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2))

/-- At a heat-scaled chord the coefficient from the arctangent is
exactly 1/(16π); the explicit logarithm is subleading. -/
theorem scalar_chord_tip {y : ℝ} (hy : 0≤y) :
    Tendsto (fun r => sqrt r * scalarHalfVariance r (sqrt r*y)) (𝓝[>] 0)
      (𝓝 (y/(16*π))) := by
  rcases eq_or_lt_of_le hy with h | h
  · subst y
    simp [scalarHalfVariance]
  have root : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (by simpa using (continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto : Tendsto sqrt (𝓝 (0:ℝ)) (𝓝 0)).mono_left
      nhdsWithin_le_nhds
  have hr : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨root, by filter_upwards [self_mem_nhdsWithin] with r h' using sqrt_pos.mpr h'⟩
  let u (r : ℝ) := (y/2)*(sqrt r)⁻¹
  have uinf : Tendsto u (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hr).const_mul_atTop (by positivity)
  have arc : Tendsto (fun r => arctan (u r)) (𝓝[>] 0) (𝓝 (π/2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp uinf
  have lr : Tendsto (fun r : ℝ => log (r+y^2/4)) (𝓝[>] 0) (𝓝 (log (y^2/4))) := by
    apply (Real.continuousAt_log (by positivity : y^2/4≠0)).tendsto.comp
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi (0:ℝ)))).add_const (y^2/4)
  have small : Tendsto (fun r => sqrt r*log (1+(u r)^2)) (𝓝[>] 0) (𝓝 0) := by
    have q : Tendsto (fun r => sqrt r*log (r+y^2/4)-sqrt r*log r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (root.mul lr).sub sqrt_log_tip
    apply q.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have sr := sq_sqrt hr.le
    have eq : 1+(u r)^2 = (r+y^2/4)/r := by
      dsimp [u]
      rw [mul_pow,inv_pow,sr]
      field_simp
      ring
    rw [eq,Real.log_div (by positivity) hr.ne',mul_sub]
  have t := ((arc.const_mul (y/2)).sub (small.div_const 2)).div_const (4*π^2)
  rw [show y / 2 * (π / 2) - 0 / 2 = y*π/4 by ring, show (y*π/4)/(4*π^2)=y/(16*π) by field_simp; norm_num] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hx
  change 0<r at hx
  have sr := sq_sqrt hx.le
  have nz := (sqrt_pos.mpr hx).ne'
  have ueq : sqrt r*y/(2*r) = u r := by
    dsimp [u]
    field_simp
    nlinarith [congrArg (y*·) sr]
  have ur : sqrt r*u r=y/2 := by dsimp [u]; field_simp
  dsimp only [scalarHalfVariance]
  rw [ueq]
  calc
    _ = (sqrt r * u r * arctan (u r) - sqrt r*log (1+u r^2)/2)/(4*π^2) := by rw [ur]
    _ = _ := by ring


/-- Integral of the zero-image scalar covariance after using the separation
of the two points on the straight lifted chord as the integration variable. -/
theorem scalar_half_variance_integral {r : ℝ} (hr : 0<r) (ℓ : ℝ) :
    (∫ s in (0:ℝ)..ℓ, (ℓ-s)/((2*r)^2+s^2))/(4*π^2) = scalarHalfVariance r ℓ := by
  let d := 2*r
  have hd : 0<d := by dsimp [d]; positivity
  let g (s : ℝ) := (ℓ/d)*arctan (s/d) - log (1+(s/d)^2)/2
  have deriv (s : ℝ) : HasDerivAt g ((ℓ-s)/(d^2+s^2)) s := by
    have hlin := (hasDerivAt_id s).div_const d
    have hlog := ((hlin.pow 2).const_add 1).log (by change 1+(s/d)^2 ≠ 0; positivity)
    have raw := (hlin.arctan.const_mul (ℓ/d)).sub (hlog.div_const 2)
    apply raw.congr_deriv
    have den : 0 < d^2+s^2 := by positivity
    have e : 1+(s/d)^2 = (d^2+s^2)/d^2 := by field_simp
    dsimp
    rw [e]
    field_simp
  have hc : Continuous (fun s : ℝ => (ℓ-s)/(d^2+s^2)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro s
    positivity
  have primitive := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := ℓ)
    (fun s _ => deriv s) (hc.intervalIntegrable ..)
  change (∫ s in (0:ℝ)..ℓ, (ℓ-s)/(d^2+s^2))/(4*π^2) = _
  rw [primitive]
  simp [g,scalarHalfVariance,d]


/-- Periodic-image and longitudinal-projection errors bounded by the
source logarithmic estimate preserve the coefficient for each lifted chord. -/
theorem chord_tip_with_log_error {y : ℝ} (hy : 0≤y) (A : ℝ → ℝ)
    (C : ℝ) (herr : ∀ᶠ r in 𝓝[>] (0:ℝ),
      |A r - scalarHalfVariance r (sqrt r*y)| ≤ C*(1+|log r|)) :
    Tendsto (fun r => sqrt r * A r) (𝓝[>] 0) (𝓝 (y/(16*π))) := by
  have hs : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sqrt_zero] using
      ((continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have hl : Tendsto (fun r : ℝ => sqrt r*|log r|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_mul, abs_of_nonneg (sqrt_nonneg _),abs_zero] using sqrt_log_tip.abs
  have hmaj := (hs.add hl).const_mul C
  simp only [zero_add,mul_zero] at hmaj
  have hd : Tendsto (fun r => sqrt r * (A r - scalarHalfVariance r (sqrt r*y))) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hmaj
    filter_upwards [herr] with r h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans_eq (by ring)
  simpa [mul_sub] using hd.add (scalar_chord_tip hy)

open MeasureTheory.Measure in
/-- In the three-dimensional heat-step law with covariance 2κI, the
normalized tenth radial moment equals 3·5·7·9·11·(2κ)^5. Both sides
use the same unnormalized Gaussian density on the actual spatial volume. -/
theorem heat_step_tenth_moment {κ : ℝ} (hκ : 0<κ) :
    (∫ y : EuclideanSpace ℝ (Fin 3), ‖y‖^10 * exp (-(‖y‖^2/(4*κ)))) =
      10395*(2*κ)^5 * ∫ y : EuclideanSpace ℝ (Fin 3), exp (-(‖y‖^2/(4*κ))) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let b := (4*κ)⁻¹
  have hb : 0<b := by dsimp [b]; positivity
  have mom (n : ℕ) : (∫ x in Ioi (0:ℝ), x^(n+2) * exp (-(x^2/(4*κ)))) =
      b^(-((n:ℝ)+3)/2) * (1/2) * Gamma (((n:ℝ)+3)/2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((n+2:ℕ):ℝ))
      (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) hb
    rw [show ((n+2:ℕ):ℝ)+1=(n:ℝ)+3 by push_cast; ring] at h
    rw [←h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only
    rw [Real.rpow_natCast, Real.rpow_two]
    dsimp [b]
    ring_nf
  let vol : Measure E := volume
  have d : Module.finrank ℝ E = 3 := by simp [E]
  have radial (n : ℕ) : (∫ y : E, ‖y‖^n*exp (-(‖y‖^2/(4*κ))) ∂vol) =
      (3*vol.real (Metric.ball 0 1))*(b^(-((n:ℝ)+3)/2) * (1/2) * Gamma (((n:ℝ)+3)/2)) := by
    rw [←mom n]
    have h := integral_fun_norm_addHaar vol (fun x : ℝ => x^n*exp (-(x^2/(4*κ))))
    rw [d] at h
    norm_num [nsmul_eq_mul,smul_eq_mul] at h
    rw [h, ←mul_assoc]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only
    rw [pow_add]
    ring
  have h0 := radial 0
  have h10 := radial 10
  norm_num at h0 h10
  have Γ' (t : ℝ) (ht : 0<t) := Gamma_add_one ht.ne'
  have g : Gamma (13/2) = (10395/32)*Gamma (3/2) := by
    rw [show (13/2:ℝ)=11/2+1 by norm_num, Γ' _ (by norm_num),
      show (11/2:ℝ)=9/2+1 by norm_num, Γ' _ (by norm_num),
      show (9/2:ℝ)=7/2+1 by norm_num, Γ' _ (by norm_num),
      show (7/2:ℝ)=5/2+1 by norm_num, Γ' _ (by norm_num),
      show (5/2:ℝ)=3/2+1 by norm_num, Γ' _ (by norm_num)]
    ring
  have eb : b^(-(13/2):ℝ) = (4*κ)^5*b^(-(3/2):ℝ) := by
    rw [show (-(13/2):ℝ) = (-5:ℝ) + -(3/2) by norm_num, rpow_add hb, rpow_neg hb.le]
    have id : (b^(5:ℝ))⁻¹ = (4*κ)^5 := by
      rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,← inv_pow,show b⁻¹=4*κ by simp only [b,inv_inv]]
    rw [id]
  change (∫ y : E, ‖y‖^10 * exp (-(‖y‖^2/(4*κ))) ∂vol) =
      10395*(2*κ)^5 * ∫ y : E, exp (-(‖y‖^2/(4*κ))) ∂vol
  rw [h0,h10,g]
  rw [eb]
  ring

/-- Any positive Coulomb observable with one finite moment above ten
has negligible mass at the neutral-tip tail scale. -/
theorem lighter_tail_of_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H : Ω → ℝ) (h0 : ∀ ω, 0≤H ω) {q : ℝ} (hq : 10<q)
    (hi : Integrable (fun ω => H ω^q) μ) :
    Tendsto (fun t : ℝ => t^10*μ.real {ω | t<H ω}) atTop (𝓝 0) := by
  let M := ∫ ω, H ω^q ∂μ
  have mq : 0<q := by linarith
  have lim : Tendsto (fun t : ℝ => M*t^(10-q)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have bound := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => rpow_nonneg (h0 ω) q) hi (t^q)
    have incl : {ω | t<H ω} ⊆ {ω | t^q ≤ H ω^q} :=
      fun ω h => rpow_le_rpow ht.le (le_of_lt h) mq.le
    have m : μ.real {ω | t<H ω} ≤ M/t^q := (le_div_iff₀ (rpow_pos_of_pos ht q)).mpr
      (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_left (measureReal_mono incl)
        (rpow_nonneg ht.le q)).trans bound)
    apply (mul_le_mul_of_nonneg_left m (pow_nonneg ht.le 10)).trans_eq
    rw [rpow_sub ht,show t^(10:ℝ)=t^(10:ℕ) by norm_num]
    ring

private theorem scaled_tail_limit {T : ℝ → ℝ} {D c : ℝ}
    (h : Tendsto (fun t : ℝ => t^10*T t) atTop (𝓝 D)) (hc : 0<c) :
    Tendsto (fun t : ℝ => t^10*T (c*t)) atTop (𝓝 (D/c^10)) := by
  have h' := (h.comp (tendsto_id.const_mul_atTop hc)).div_const (c^10)
  apply h'.congr
  intro t
  dsimp
  rw [mul_pow]
  field_simp

/-- Adding the positive path Coulomb contribution with its finite higher
moment does not change the tail coefficient, even when it is sampled on
exactly the same radial history as the Wilson phase. -/
theorem tenth_tail_add_coulomb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A H : Ω → ℝ) (h0 : ∀ ω, 0≤H ω) {q D : ℝ} (hq : 10<q)
    (hi : Integrable (fun ω => H ω^q) μ)
    (h : Tendsto (fun t : ℝ => t^10*μ.real {ω | t<A ω}) atTop (𝓝 D)) :
    Tendsto (fun t : ℝ => t^10*μ.real {ω | t<A ω+H ω}) atTop (𝓝 D) := by
  have light := lighter_tail_of_moment μ H h0 hq hi
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h.eventually (lt_mem_nhds ha),eventually_gt_atTop (0:ℝ)] with t ht ht0
    apply ht.trans_le
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht0.le _)
    exact measureReal_mono (fun ω hω => by dsimp at hω ⊢; linarith [h0 ω])
  · intro b hb
    have near : Tendsto (fun c : ℝ => D/c^10) (𝓝[<] 1) (𝓝 D) := by
      simpa using (tendsto_const_nhds (x := D)).div
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Iio 1))).pow 10) (by norm_num)
    have choose := (near.eventually (gt_mem_nhds hb)).and ((lt_mem_nhds zero_lt_one).filter_mono
      (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Iio 1)) |>.and self_mem_nhdsWithin)
    obtain ⟨c,hc,hc0,hc1⟩ := choose.exists
    have pos : 0<1-c := sub_pos.mpr hc1
    have sum := (scaled_tail_limit (T := fun t => μ.real {ω | t<A ω}) h hc0).add
      (scaled_tail_limit (T := fun t => μ.real {ω | t<H ω}) light pos)
    simp only [zero_div,add_zero] at sum
    filter_upwards [sum.eventually (gt_mem_nhds hc),eventually_gt_atTop (0:ℝ)] with t ht ht0
    apply lt_of_le_of_lt _ ht
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht0.le _)
    have incl : {ω | t<A ω+H ω} ⊆ {ω | c*t<A ω} ∪ {ω | (1-c)*t<H ω} := by
      intro ω hω
      change c*t<A ω ∨ (1-c)*t<H ω
      change t<A ω+H ω at hω
      by_cases ha : c*t<A ω
      · exact Or.inl ha
      · right
        linarith
    exact (measureReal_mono incl).trans (measureReal_union_le ..)

open MeasureTheory.Measure

abbrev HeatStepSpace := EuclideanSpace ℝ (Fin 3)

private def density (κ : ℝ) (y : HeatStepSpace) := exp (-(‖y‖^2/(4*κ)))

private theorem denMoment {κ : ℝ} (hk : 0<κ) (n : ℕ) :
    Integrable (fun y : HeatStepSpace => density κ y * ‖y‖^n) := by
  apply (integrable_fun_norm_addHaar volume (f := fun x : ℝ => exp (-(x^2/(4*κ)))*x^n)).2
  have q := integrableOn_rpow_mul_exp_neg_mul_sq (b := (4*κ)⁻¹) (s := ((n+2:ℕ):ℝ))
    (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  apply q.congr_fun _ measurableSet_Ioi
  intro x _
  dsimp only
  rw [Real.rpow_natCast]
  simp only [smul_eq_mul]
  change _ = x^(Module.finrank ℝ HeatStepSpace-1)*(exp (-(x^2/(4*κ)))*x^n)
  rw [show Module.finrank ℝ HeatStepSpace = 3 by simp [HeatStepSpace]]
  norm_num
  rw [pow_add]
  ring_nf

private def heatMass (κ : ℝ) := ∫ y : HeatStepSpace, density κ y

private theorem heatMass_pos {κ : ℝ} (hk : 0<κ) : 0<heatMass κ := by
  apply integral_exp_pos
  simpa [density] using denMoment hk 0

/-- The centered heat-step law on Euclidean three-space, with kernel density
proportional to exp(-‖y‖²/(4κ)). -/
def heatStepLaw (κ : ℝ) : Measure HeatStepSpace :=
  volume.withDensity (fun y => ENNReal.ofReal (density κ y/heatMass κ))

theorem heat_step_probability {κ : ℝ} (hk : 0<κ) : IsProbabilityMeasure (heatStepLaw κ) := by
  constructor
  have hd : Integrable (density κ) := by simpa using denMoment hk 0
  rw [heatStepLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal (hd.div_const _) (Eventually.of_forall fun y =>
      div_nonneg (exp_pos _).le (heatMass_pos hk).le),integral_div,←heatMass,div_self (heatMass_pos hk).ne',
      ENNReal.ofReal_one]

theorem heat_step_moments {κ : ℝ} (hk : 0<κ) (n : ℕ) :
    Integrable (fun y : HeatStepSpace => ‖y‖^n) (heatStepLaw κ) := by
  unfold heatStepLaw
  rw [integrable_withDensity_iff_integrable_smul' (by unfold density; fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply ((denMoment hk n).div_const (heatMass κ)).congr
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (show 0≤density κ y from (exp_pos _).le) (heatMass_pos hk).le),smul_eq_mul]
  ring

theorem heat_step_expected_tenth {κ : ℝ} (hk : 0<κ) :
    (∫ y : HeatStepSpace, ‖y‖^10 ∂heatStepLaw κ) = 10395*(2*κ)^5 := by
  unfold heatStepLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold density; fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have eq (y : HeatStepSpace) :
      (ENNReal.ofReal (density κ y/heatMass κ)).toReal • ‖y‖^10 =
        (‖y‖^10 * exp (-(‖y‖^2/(4*κ)))) / heatMass κ := by
    rw [ENNReal.toReal_ofReal (div_nonneg (show 0≤density κ y from (exp_pos _).le) (heatMass_pos hk).le),smul_eq_mul]
    dsimp [density]
    ring
  simp_rw [eq]
  rw [integral_div,heat_step_tenth_moment hk]
  exact mul_div_cancel_right₀ _ (heatMass_pos hk).ne'

/-- The short-chord scalar bound and a quadratic global bound on long lifts
already give a uniform twelfth moment after rescaling the common heat step.
The displacement and its cutoff are evaluated on the same vector. -/
theorem chord_twelfth_heat_moment {κ c C : ℝ} (hk : 0<κ) (hc : 0<c) (hC : 0≤C)
    (A : ℝ → HeatStepSpace → ℝ) (ma : Measurable (Function.uncurry A))
    (hn : ∀ r y, 0≤A r y)
    (short : ∀ r y, 0<r → r≤1 → sqrt r*‖y‖≤c →
      A r y ≤ C*((sqrt r*‖y‖)^2 + (sqrt r*‖y‖)/r))
    (long : ∀ r y, 0<r → r≤1 → c<sqrt r*‖y‖ →
      A r y ≤ C*(1+r⁻¹^2)*(sqrt r*‖y‖)^2) :
    ∃ K : ℝ, ∀ r : ℝ, 0<r → r≤1 →
      Integrable (fun y => (sqrt r*A r y)^12) (heatStepLaw κ) ∧
      (∫ y, (sqrt r*A r y)^12 ∂heatStepLaw κ) ≤ K := by
  haveI := heat_step_probability hk
  let D := C*(1+c⁻¹)
  have hD : 0≤D := mul_nonneg hC (by positivity)
  let Q (y : HeatStepSpace) := (3*D)^12*(1+‖y‖^36)
  have hQ : Integrable Q (heatStepLaw κ) := ((integrable_const (1:ℝ)).add (heat_step_moments hk 36)).const_mul _
  refine ⟨∫ y, Q y ∂heatStepLaw κ,?_⟩
  intro r hr h1
  have root := sqrt_pos.mpr hr
  have root1 : sqrt r ≤ 1 := (sqrt_le_one).mpr h1
  have sr := sq_sqrt hr.le
  have scale_le : sqrt r*r≤1 := mul_le_one₀ root1 hr.le h1
  have ma' : Measurable (A r) := by
    change Measurable ((Function.uncurry A) ∘ Prod.mk r)
    exact ma.comp (measurable_prodMk_left (x := r))
  have bound (y : HeatStepSpace) : (sqrt r*A r y)^12 ≤ Q y := by
    let t := ‖y‖
    have ht : 0≤t := norm_nonneg _
    have hD1 : C≤D := by dsimp [D]; nlinarith [mul_nonneg hC (inv_pos.mpr hc).le]
    have estimate : sqrt r*A r y ≤ D*(t+t^2+t^3) := by
      by_cases h : sqrt r*t≤c
      · have e := mul_le_mul_of_nonneg_left (short r y hr h1 h) root.le
        change sqrt r*A r y ≤ sqrt r*(C*((sqrt r*t)^2+(sqrt r*t)/r)) at e
        apply e.trans
        have id : sqrt r*(C*((sqrt r*t)^2+(sqrt r*t)/r)) = C*((sqrt r*r)*t^2+t) := by
          field_simp
          nlinarith [congrArg (fun z => C*t*z) sr,congrArg (fun z => C*t^2*r*sqrt r*z) sr]
        rw [id]
        calc
          _ ≤ C*(t^2+t) := by gcongr; nlinarith [mul_le_mul_of_nonneg_right scale_le (sq_nonneg t)]
          _ ≤ D*(t+t^2+t^3) := by
            apply mul_le_mul hD1 _ (by positivity) hD
            linarith [pow_nonneg ht 3]
      · have e := mul_le_mul_of_nonneg_left (long r y hr h1 (lt_of_not_ge h)) root.le
        change sqrt r*A r y ≤ sqrt r*(C*(1+r⁻¹^2)*(sqrt r*t)^2) at e
        apply e.trans
        have id : sqrt r*(C*(1+r⁻¹^2)*(sqrt r*t)^2) = C*((sqrt r*r)*t^2 + (sqrt r)⁻¹*t^2) := by
          rw [←sr,sqrt_sq root.le]
          field_simp
        have gt : (sqrt r)⁻¹ ≤ c⁻¹*t := by
          rw [inv_mul_eq_div,←one_div,div_le_div_iff₀ root hc]
          nlinarith [lt_of_not_ge h]
        rw [id]
        calc
          _ ≤ C*(t^2+(c⁻¹*t)*t^2) := by
            apply mul_le_mul_of_nonneg_left _ hC
            exact add_le_add (by nlinarith [mul_le_mul_of_nonneg_right scale_le (sq_nonneg t)])
              (mul_le_mul_of_nonneg_right gt (sq_nonneg t))
          _ ≤ D*(t+t^2+t^3) := by
            dsimp [D]
            nlinarith [mul_nonneg hC ht,mul_nonneg hC (pow_nonneg ht 3),
              mul_nonneg (mul_nonneg hC (inv_pos.mpr hc).le) (add_nonneg ht (sq_nonneg t))]
    have tdom : t+t^2+t^3 ≤ 3*max 1 (t^3) := by
      by_cases ht1 : t≤1
      · rw [max_eq_left (pow_le_one₀ ht ht1)]
        linarith [pow_le_one₀ ht ht1 (n := 2),pow_le_one₀ ht ht1 (n := 3)]
      · have one : 1≤t := le_of_not_ge ht1
        rw [max_eq_right (one_le_pow₀ one)]
        have a := pow_le_pow_right₀ one (by decide : (2:ℕ) ≤ 3)
        have b := pow_le_pow_right₀ one (by decide : (1:ℕ) ≤ 3)
        simp only [pow_one] at b
        linarith
    have estimate' : sqrt r*A r y ≤ (3*D)*max 1 (t^3) :=
      estimate.trans ((mul_le_mul_of_nonneg_left tdom hD).trans_eq (by ring))
    have lift := pow_le_pow_left₀ (mul_nonneg root.le (hn _ _)) estimate' 12
    apply lift.trans
    rw [mul_pow]
    change (3*D)^12*(max 1 (t^3))^12 ≤ (3*D)^12*(1+t^36)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : t^3≤1
    · rw [max_eq_left h,one_pow]; linarith [pow_nonneg ht 36]
    · rw [max_eq_right (le_of_not_ge h),←pow_mul]; norm_num
  have hI : Integrable (fun y => (sqrt r*A r y)^12) (heatStepLaw κ) := by
    apply hQ.mono' (by fun_prop)
    refine Eventually.of_forall fun y => ?_
    change ‖(sqrt r*A r y)^12‖ ≤ Q y
    rw [Real.norm_of_nonneg (by positivity : 0≤(sqrt r*A r y)^12)]
    exact bound y
  exact ⟨hI,integral_mono hI hQ bound⟩
end UV.NeutralTipCharge
