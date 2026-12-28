import UV.MagneticRateRadial
import UV.MagneticRateGenerator
import UV.MagneticRateTail
import UV.MagneticRatePreparation

/-! Variable-rate horizontal magnetic comparison on the periodic scalar
normal surface. The same fibre semigroup gives the uncontracted operator
coefficient, prepared response and unweighted trace. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ExpandedRadialOperator UV.ContinueCollarHSIdentity

variable (d : RadialRate) {x t : ℝ}

theorem radialRow_sub (j : ℤ) (v w : ModeSpace) :
    radialRow j (v-w)=radialRow j v-radialRow j w := by
  have h : row j (v-w)=row j v-row j w := by apply lp.ext;rfl
  rw [radialRow,h,map_sub]
  rfl

theorem radialRow_scale (j : ℤ) (a : ℝ) (v : ModeSpace) :
    radialRow j (a • v)=a • radialRow j v := by
  rw [←Complex.coe_smul,←Complex.coe_smul,radialRow,row_smul,map_smul]
  rfl

theorem physical_rate (j : ℤ) (v : ModeSpace) :
    ∀ᵐ r ∂radialMeasure,radialRow j (rate (physical d) v) r=
      (d.κ r:ℂ)*radialRow j v r := by
  change ∀ᵐ r ∂radialMeasure,radialRow j (d.hi • v-(physical d).W v) r=_
  rw [radialRow_sub,radialRow_scale,physical_defect]
  let u := radialRow j v
  filter_upwards [Lp.coeFn_sub (d.hi • u) (radialDefect d u),Lp.coeFn_smul d.hi u,
    (defect_lp d u).coeFn_toLp] with r h1 h2 h3
  change (d.hi • u-radialDefect d u) r= (d.κ r:ℂ)*u r
  rw [h1,Pi.sub_apply,h2,Pi.smul_apply,Complex.real_smul,
    show radialDefect d u r=defect d r*u r from h3,defect,Complex.ofReal_sub]
  ring

theorem fibre_strong (m : Medium) (hx : 0≤x) (v : ModeSpace) (T : ℝ) :
    ContinuousOn (fun t => fibre m x t v) (Icc 0 T) := by
  refine ((show ContinuousOn (fun t : ℝ => exp (-(t*m.M)*x)) (Icc 0 T)
    by fun_prop).smul (evolved_cont m v hx T)).congr ?_
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simp [fibre_zero,evolved_start]
  exact fibre_evolved m v hx h

theorem physical_evolution (hx : 0≤x) :
    fibre (physical d) x 0=1 ∧
    (∀ s t : ℝ,0≤s → 0≤t →
      fibre (physical d) x (s+t)=fibre (physical d) x s*fibre (physical d) x t) ∧
    (∀ v T,ContinuousOn (fun t => fibre (physical d) x t v) (Icc 0 T)) ∧
    (∀ t : ℝ,0<t → ‖fibre (physical d) x t‖≤1) ∧
    (∀ v w : ModeSpace,
      HasDerivWithinAt (fun t => fibre (physical d) x t v) (-w) (Ioi 0) 0 ↔
        normalGraph v (w-x • rate (physical d) v)) := by
  refine ⟨fibre_zero _ _,fun _ _ hs ht => fibre_add _ hx hs ht,fibre_strong _ hx,?_,fibre_generator _ hx⟩
  intro t ht
  exact (fibre_est _ ht hx).trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (mul_nonneg ht.le (sub_nonneg.mpr (physical d).decay.le))) hx))

theorem physical_quadratic (ht : 0<t) :
    Tendsto (fun b => (b^2)⁻¹ • lossOp (physical d) b t)
      (𝓝[≠] 0) (𝓝 (scalarMagneticQuadratic • normalModeHeat t)) :=
  horizontal_quadratic _ ht

theorem physical_prepared {ι : Type*} [Countable ι] {p : ι → ℝ}
    (hs : Summable p) (hp : ∀ i,0≤p i) (hn : ∃ i,0<p i)
    {v : ι → ModeSpace} (hv : ∀ i, ‖v i‖=1) {T : ℝ} (hT : 0<T) :
    (∀ t : ℝ, 0<t → Tendsto (fun b => prepared p v (lossOp (physical d) b t)/b^2)
      (𝓝[≠] 0) (𝓝 (scalarMagneticQuadratic * prepared p v (normalModeHeat t)))) ∧
    ¬ IntegrableOn (fun t => scalarMagneticQuadratic*prepared p v (normalModeHeat t)/t)
        (Ioc 0 T) ∧
    ∀ η : ℝ,0<η → ∃ δ : ℝ,0<δ ∧ ∀ x y : ℝ,0<x → x≤y → y<δ →
      |(∫ t in Ioc x y,scalarMagneticQuadratic * prepared p v (normalModeHeat t)/t) -
        scalarMagneticQuadratic * (∑' i,p i) * log (y/x)| ≤ η*log (y/x) := by
  have h := prepared_coefficient (physical d) hs hp hn hv hT
  exact ⟨h.1,h.2,fun _ he => normalMode_log_estimate hs hv he⟩

theorem physical_trace (b : ℝ) :
    (∀ t : ℝ, 0<t → Summable (fun i => ‖entry (lossOp (physical d) b t) i‖)) ∧
    Tendsto (fun t : ℝ => t • tr (lossOp (physical d) b t)) (𝓝[>] 0)
      (𝓝 ((b^2/(60*(4*π)^2):ℝ):ℂ)) :=
  ⟨fun _ ht => (horizontal_trace _ ht b).1,full_short_time _ b⟩

theorem physical_coefficients (ht : 0<t) :
    (∀ᶠ b : ℝ in 𝓝 0,HasSum (fun k => b^(k+2) • traceCoefficient (physical d) k t)
      (tr (lossOp (physical d) b t))) ∧
    (∀ k : ℕ, Odd k → traceCoefficient (physical d) k t=0) ∧
    (∀ k : ℕ,2≤k → IntegrableOn (fun s => s⁻¹ • traceCoefficient (physical d) k s)
        (Ioo 0 1)) := by
  refine ⟨?_,fun k hk => by simp [traceCoefficient,analyticLoss.even k hk],
    fun k hk => higher_integrable _ k hk⟩
  let m := physical d
  have hc : Continuous (fun b : ℝ => |b*(t*(m.M+m.D))|) := by fun_prop
  filter_upwards [(hc.tendsto 0).eventually
    (gt_mem_nhds (by simpa using analyticLoss.pos))] with b hb
  exact horizontal_series m ht hb

end UV.HorizontalField
