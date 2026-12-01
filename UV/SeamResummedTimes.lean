import UV.SeamResummedEnergy
import UV.SeamResummedLaw
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The fixed-time pair comparison and integration over the hopping simplex. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Filter Set Real
open scoped Topology NNReal ENNReal

/-- A fixed pair of distinct hop times may have its own joint-density bound.
A finite product reference measure and a single reference chord tail bound
give the twentieth-power joint energy estimate without independence of the
actual two radial observations. -/
theorem pair_twentieth_bound {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) (ν : Measure S) [IsFiniteMeasure ν]
    (P Q : Ω → S) (hP : Measurable P) (hQ : Measurable Q)
    (a : S → ℝ) (ma : Measurable a) (K : ℝ≥0) {C : ℝ}
    (joint : μ.map (fun ω => (P ω, Q ω)) ≤ K • ν.prod ν)
    (one : ∀ t : ℝ, 0 < t → t^10 * ν.real {p | t < a p} ≤ C) {t : ℝ} (ht : 0 < t) :
    t^20 * μ.real ({ω | t < a (P ω)} ∩ {ω | t < a (Q ω)}) ≤ K * C^2 := by
  let e := {p | t < a p}
  have me : MeasurableSet e := measurableSet_lt measurable_const ma
  have pairle : μ.real ({ω | t < a (P ω)} ∩ {ω | t < a (Q ω)}) ≤ K * (ν.real e * ν.real e) := by
    calc
      _ = (μ.map (fun ω => (P ω, Q ω))).real (e ×ˢ e) :=
        (map_measureReal_apply (hP.prodMk hQ) (me.prod me)).symm
      _ ≤ (K • ν.prod ν).real (e ×ˢ e) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (joint _)
      _ = _ := by rw [measureReal_nnreal_smul_apply, measureReal_prod_prod]
  have nn : 0 ≤ t^10 * ν.real e := mul_nonneg (pow_nonneg ht.le 10) measureReal_nonneg
  calc
    _ ≤ t^20 * (K * (ν.real e * ν.real e)) := mul_le_mul_of_nonneg_left pairle (pow_nonneg ht.le 20)
    _ = K * (t^10 * ν.real e)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn (one t ht) 2) K.2

/-- The distinct-time comparison need only hold with a finite constant for
this particular pair of times. -/
theorem negligible_pair_of_twentieth_bound {J : ℝ → ℝ} {C : ℝ}
    (nn : ∀ t, 0 ≤ J t) (budget : ∀ t, 0 < t → t^20 * J t ≤ C) :
    Tendsto (fun t : ℝ => t^10 * J t) atTop (𝓝 0) := by
  have up := (tendsto_pow_atTop (α:=ℝ) (by decide : 10 ≠ 0)).const_div_atTop C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using mul_nonneg (pow_nonneg ht.le _) (nn _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  apply (le_div_iff₀ (pow_pos ht 10)).2
  convert budget t ht using 1; ring

/-- Average the conditional tail over any probability law of ordered
hop times. Pointwise asymptotics and the common h²¹ bound pass through
the integral even when the two-time heat bound grows near coincidences. -/
theorem averaged_hop_tail {T : Type*} [MeasurableSpace T]
    (σ : Measure T) [IsProbabilityMeasure σ] (p : ℝ → T → ℝ) (h : ℕ) {D C : ℝ}
    (meas : ∀ t, AEStronglyMeasurable (p t) σ) (nn : ∀ t τ, 0 ≤ p t τ)
    (pointwise : ∀ᵐ τ ∂σ, Tendsto (fun t : ℝ => t^10 * p t τ) atTop (𝓝 ((h:ℝ)*D)))
    (budget : ∀ t : ℝ, 1 ≤ t → ∀ᵐ τ ∂σ, t^10 * p t τ ≤ C*(h:ℝ)^21) :
    Tendsto (fun t : ℝ => t^10 * ∫ τ, p t τ ∂σ) atTop (𝓝 ((h:ℝ)*D)) ∧
    (∀ t : ℝ, 1 ≤ t → t^10 * (∫ τ, p t τ ∂σ) ≤ C*(h:ℝ)^21) := by
  let f := fun (t : ℝ) (τ : T) => t^10 * p t τ
  have lim := tendsto_integral_filter_of_dominated_convergence (μ:=σ) (F:=f) (f:=fun _ => (h:ℝ)*D)
    (fun _ => C*(h:ℝ)^21) (Eventually.of_forall fun t => (meas t).const_mul _) (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      filter_upwards [budget t ht] with τ hb
      rwa [Real.norm_of_nonneg (mul_nonneg (by positivity : 0 ≤ t^10) (nn t τ))])
    (integrable_const _) pointwise
  simp only [f, integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul] at lim
  refine ⟨lim,?_⟩
  intro t ht
  have bd := budget t ht
  have intf : Integrable (f t) σ := (integrable_const (C*(h:ℝ)^21)).mono' ((meas t).const_mul _) (by
    filter_upwards [bd] with τ hb
    rwa [Real.norm_of_nonneg (mul_nonneg (by positivity : 0 ≤ t^10) (nn t τ))])
  have H := integral_mono_ae intf (integrable_const (C*(h:ℝ)^21)) bd
  simpa [f,integral_const_mul] using H


/-- Appending two independent heat marks to a pair of radial observations
preserves its fixed-time domination constant. The rearrangement pairs each
radius with its own increment. -/
theorem marked_pair_domination {R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]
    (ρ : Measure R) (γ : Measure Y) [IsFiniteMeasure ρ] [IsFiniteMeasure γ]
    (joint : Measure (R × R)) (K : ℝ≥0) (bound : joint ≤ K • ρ.prod ρ) :
    ((joint.prod (γ.prod γ)).map (fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)))) ≤
      K • ((ρ.prod γ).prod (ρ.prod γ)) := by
  have middle : MeasurePreserving (fun p : R × Y × Y => (p.2.1, (p.1,p.2.2)))
      (ρ.prod (γ.prod γ)) (γ.prod (ρ.prod γ)) :=
    (measurePreserving_prodAssoc γ ρ γ).comp
      (((Measure.measurePreserving_swap (μ:=ρ) (ν:=γ)).prod (MeasurePreserving.id γ)).comp
        (measurePreserving_prodAssoc ρ γ γ).symm)
  have arrange : MeasurePreserving (fun p : (R × R) × (Y × Y) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((ρ.prod ρ).prod (γ.prod γ)) ((ρ.prod γ).prod (ρ.prod γ)) :=
    (measurePreserving_prodAssoc ρ γ (ρ.prod γ)).symm.comp
      (((MeasurePreserving.id ρ).prod middle).comp (measurePreserving_prodAssoc ρ ρ (γ.prod γ)))
  have tagged : joint.prod (γ.prod γ) ≤ ((K:ℝ≥0∞) • ρ.prod ρ).prod (γ.prod γ) := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.prod_apply hs, Measure.prod_apply hs]
    exact lintegral_mono' bound (fun _ => le_rfl)
  rw [Measure.prod_smul_left] at tagged
  have pushed := Measure.map_mono tagged arrange.measurable
  rw [Measure.map_smul, arrange.map_eq] at pushed
  exact pushed

open ProbabilityTheory in
/-- The nonnegative cost law integrated over ordered times has the hD
tail and the same h²¹ bound. A Markov kernel on squared-energy costs makes
the average used in the odd mixture an actual pushforward probability law. -/
theorem averaged_cost_law {T : Type*} [MeasurableSpace T] (σ : Measure T) [IsProbabilityMeasure σ]
    (K : Kernel T ℝ≥0) [IsMarkovKernel K] (h : ℕ) {D C : ℝ}
    (pointwise : ∀ᵐ τ ∂σ, Tendsto (fun t : ℝ => t^10 * (K τ).real {x | t < (x:ℝ)}) atTop (𝓝 ((h:ℝ)*D)))
    (budget : ∀ t : ℝ, 1 ≤ t → ∀ᵐ τ ∂σ, t^10 * (K τ).real {x | t < (x:ℝ)} ≤ C*(h:ℝ)^21) :
    Tendsto (fun t : ℝ => t^10 * (K ∘ₘ σ).real {x | t < (x:ℝ)}) atTop (𝓝 ((h:ℝ)*D)) ∧
      (∀ t : ℝ, 1 ≤ t → t^10 * (K ∘ₘ σ).real {x | t < (x:ℝ)} ≤ C*(h:ℝ)^21) := by
  have me (t : ℝ) : MeasurableSet {x : ℝ≥0 | t < (x:ℝ)} := measurableSet_lt measurable_const measurable_subtype_coe
  have law (t : ℝ) : (K ∘ₘ σ).real {x | t < (x:ℝ)} = ∫ τ, (K τ).real {x | t < (x:ℝ)} ∂σ := by
    simp only [measureReal_def, Measure.bind_apply (me t) K.aemeasurable]
    exact (integral_toReal (K.measurable_coe (me t)).aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _)).symm
  simp_rw [law]
  exact averaged_hop_tail σ _ h (fun t => (K.measurable_coe (me t)).ennreal_toReal.aestronglyMeasurable)
    (fun _ _ => measureReal_nonneg) pointwise budget

end UV.SeamResummed
