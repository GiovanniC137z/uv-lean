import UV.HeatLinkChargeVacuum
import Mathlib.Analysis.Convex.Integral

/-! Jensen's inequality for a common moving charged radius. Each one-time
law is the squared radial mode; no independence of different visits is used. -/

noncomputable section
open Real Set Filter MeasureTheory UV.HeatLinkGround UV.HeatLinkDeterminant UV.HeatLinkMarks
open scoped ENNReal
namespace UV.MovingChargedDepth

def radialLaw (u : ℝ → ℝ) := (volume.restrict (Ioc (0:ℝ) 1)).withDensity (fun r => ENNReal.ofReal (u r^2))

theorem radial_cost {q E : ℝ} (hq : 0<q) (u g : ℝ → ℝ)
    (hu : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r∈Ioo 0 1, 0<u r)
    (h₁ : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r) (h₂ : ∀ r∈Ioo 0 1, HasDerivAt g ((potential 4 q r-E)*u r) r)
    (c : ℝ) (hc : 0≤c) :
    Integrable (fun r : ℝ => exp (c*r^(-(3/2):ℝ))) (radialLaw u) := by
  obtain ⟨_,_,_,hi⟩ := background_radial_cap (d := 4) (α := 1/2) (B := c) (C := 0) (c := 1)
    (by norm_num) hq u g hu hz hp h₁ h₂ hc le_rfl zero_lt_one (Or.inl (by norm_num))
  have hm : AEMeasurable (fun r => ENNReal.ofReal (u r^2)) (volume.restrict (Ioc 0 1)) :=
    (((hu.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable.ennreal_ofReal
  rw [radialLaw,integrable_withDensity_iff_integrable_smul₀' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply hi.congr
  refine ae_of_all _ fun r => ?_
  simp only [backgroundCap,zero_mul,add_zero,mul_one,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  norm_num

def timeLaw (T : ℝ) := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioc (0:ℝ) T)

theorem time_probability {T : ℝ} (hT : 0<T) : IsProbabilityMeasure (timeLaw T) := by
  constructor
  simp only [timeLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hT) ENNReal.ofReal_ne_top

private theorem stationary_jensen {Ω S D : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : Measure S) [IsProbabilityMeasure τ] (ν : Measure D)
    (r : S × Ω → D) (hr : Measurable r) (hstat : ∀ᵐ t ∂τ, P.map (fun X => r (t,X))=ν)
    (f : D → ℝ) (hf : Measurable f) (hpos : ∀ x, 0≤f x)
    (hi : Integrable (fun x => exp (f x)) ν) :
    let a := fun X => exp (∫ t, f (r (t,X)) ∂τ)
    Integrable a P ∧ (∫ X, a X ∂P) ≤ ∫ x, exp (f x) ∂ν := by
  intro a
  let F := fun z : S × Ω => exp (f (r z))
  have hm : Measurable F := continuous_exp.measurable.comp (hf.comp hr)
  have hM (t) : Measurable (fun X => r (t,X)) := hr.comp (measurable_const.prodMk measurable_id)
  have hI : ∀ᵐ t ∂τ, Integrable (fun X => F (t,X)) P := by
    filter_upwards [hstat] with t H
    apply (integrable_map_measure ((continuous_exp.measurable.comp hf).aestronglyMeasurable) (hM t).aemeasurable).mp
    rwa [H]
  have hEq : ∀ᵐ t ∂τ, (∫ X, F (t,X) ∂P)=∫ x, exp (f x) ∂ν := by
    filter_upwards [hstat] with t H
    rw [←H]
    exact (integral_map (hM t).aemeasurable (continuous_exp.measurable.comp hf).aestronglyMeasurable).symm
  have hnorm (z : S × Ω) : ‖F z‖=F z := Real.norm_of_nonneg (exp_pos _).le
  have hj : Integrable F (τ.prod P) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    simp_rw [hnorm]
    exact ⟨hI,(integrable_const _).congr (hEq.mono fun _ H => H.symm)⟩
  have hb : ∀ᵐ X ∂P, a X ≤ ∫ t, F (t,X) ∂τ := by
    filter_upwards [hj.prod_left_ae] with X hX
    have hxi : Integrable (fun t => f (r (t,X))) τ := hX.mono'
      (hf.comp (hr.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hpos _)]; exact (lt_add_one _).le.trans (add_one_le_exp _))
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) hxi hX
  have houter := hj.integral_prod_right
  have ha : Integrable a P := by
    apply houter.mono' (continuous_exp.measurable.comp (hf.comp hr).stronglyMeasurable.integral_prod_left'.measurable).aestronglyMeasurable
    filter_upwards [hb] with X h
    change ‖exp _‖≤_
    rwa [Real.norm_of_nonneg (exp_pos _).le]
  refine ⟨ha,(integral_mono_ae ha houter hb).trans_eq ?_⟩
  rw [←integral_prod_symm _ hj,integral_prod _ hj,integral_congr_ae hEq,integral_const,measureReal_univ_eq_one,one_smul]

theorem moving_cost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {T b : ℝ} (hT : 0<T) (hb : 0≤b) (u : ℝ → ℝ) (r : ℝ × Ω → ℝ)
    (hr : Measurable r) (hstat : ∀ t ∈ Icc 0 T, P.map (fun X => r (t,X))=radialLaw u)
    (hrpos : ∀ t X, 0≤r (t,X))
    (hcost : Integrable (fun s : ℝ => exp ((b*T)*s^(-(3/2):ℝ))) (radialLaw u)) :
    let A := fun X => exp (b*(∫ t in Ioc (0:ℝ) T, (r (t,X))^(-(3/2):ℝ)))
    Integrable A P ∧ (∫ X, A X ∂P)≤∫ X, exp ((b*T)*(r (0,X))^(-(3/2):ℝ)) ∂P := by
  letI := time_probability hT
  let f := fun s : ℝ => (b*T)*|s|^(-(3/2):ℝ)
  have hf : Measurable f := by unfold f; fun_prop
  have hpos (s) : 0≤f s := mul_nonneg (mul_nonneg hb hT.le) (rpow_nonneg (abs_nonneg _) _)
  have h0 := hstat 0 ⟨le_rfl,hT.le⟩
  have hs : ∀ᵐ t ∂timeLaw T, P.map (fun X => r (t,X))=radialLaw u :=
    (Measure.ae_smul_measure (μ := volume.restrict (Ioc (0:ℝ) T)) (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal T)⁻¹).mono fun t ht => hstat t (Ioc_subset_Icc_self ht)
  have hν : ∀ᵐ s ∂radialLaw u, 0≤s := by
    rw [←h0]
    exact (ae_map_iff (hr.comp (measurable_const.prodMk measurable_id)).aemeasurable measurableSet_Ici).mpr
      (ae_of_all _ fun X => hrpos 0 X)
  have hi : Integrable (fun s => exp (f s)) (radialLaw u) :=
    hcost.congr (hν.mono (fun s h => by simp only [f,abs_of_nonneg h]))
  have h := stationary_jensen P (timeLaw T) (radialLaw u) r hr hs f hf hpos hi
  have he (X) : (∫ t, f (r (t,X)) ∂timeLaw T)=b*(∫ t in Ioc (0:ℝ) T, (r (t,X))^(-(3/2):ℝ)) := by
    simp only [timeLaw,integral_smul_measure,f,ENNReal.toReal_inv,ENNReal.toReal_ofReal hT.le,
      smul_eq_mul,abs_of_nonneg (hrpos _ _),integral_const_mul]
    field_simp
  have ht : (∫ s, exp (f s) ∂radialLaw u)=∫ X, exp ((b*T)*(r (0,X))^(-(3/2):ℝ)) ∂P := by
    rw [←h0,integral_map (φ := fun X => r (0,X)) (f := fun s => exp (f s))
      (hr.comp (measurable_const.prodMk measurable_id)).aemeasurable (continuous_exp.measurable.comp hf).aestronglyMeasurable]
    simp only [f,abs_of_nonneg (hrpos _ _)]
  simpa only [he,ht] using h

/-- One fixed normalized lowest mode supplies every radial exponential
moment in its nonzero angular sector. -/
theorem quartic_ground_costs (J : UV.ChargedBridge.AngularCharge) :
    let c := UV.ChargedBridge.angularScale J
    let E := ‖UV.CollarEigenmode.greenOperator (UV.ChargedBridge.angularScale_pos J)‖⁻¹
    ∃ u g : ℝ → ℝ, UV.CollarEigenmode.NormalizedDirichletMode (3*c) E u g ∧
      (∀ s∈Ioo (0:ℝ) 1, 0<u s) ∧ ∀ b : ℝ, 0≤b →
      Integrable (fun s => exp (b*s^(-(3/2):ℝ))) (radialLaw u) := by
  intro c E
  obtain ⟨u,g,hU,hu⟩ := UV.CollarEigenmode.lowest_positive_mode (UV.ChargedBridge.angularScale_pos J)
  refine ⟨u,g,hU,hu,?_⟩
  have hv (s : ℝ) : potential 4 (3*c) s = UV.CollarEigenmode.potential (3*c) s := by
    unfold potential UV.CollarEigenmode.potential; norm_num only [rpow_ofNat]; ring
  have hc := UV.ChargedBridge.angularScale_pos J
  exact radial_cost (q := 3*c) (by dsimp [c]; positivity) u g hU.cont hU.zero hu hU.first
    (fun s hs => hv s ▸ hU.second s hs)

/-- The exponential-moment premise is obtained for the actual lowest
quartic Friedrichs mode in each nonzero signed angular sector. -/
theorem quartic_moving_cost (J : UV.ChargedBridge.AngularCharge) :
    let c := UV.ChargedBridge.angularScale J
    let E := ‖UV.CollarEigenmode.greenOperator (UV.ChargedBridge.angularScale_pos J)‖⁻¹
    ∃ u g : ℝ → ℝ, UV.CollarEigenmode.NormalizedDirichletMode (3*c) E u g ∧
      (∀ s∈Ioo (0:ℝ) 1, 0<u s) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {T b : ℝ}, 0<T → 0≤b → ∀ r : ℝ × Ω → ℝ, Measurable r →
        (∀ t ∈ Icc 0 T, P.map (fun X => r (t,X))=radialLaw u) → (∀ t X, 0≤r (t,X)) →
        let A := fun X => exp (b*(∫ t in Ioc (0:ℝ) T, (r (t,X))^(-(3/2):ℝ)))
        Integrable A P ∧ (∫ X,A X ∂P)≤∫ X, exp ((b*T)*(r (0,X))^(-(3/2):ℝ)) ∂P := by
  intro c E
  obtain ⟨u,g,hU,hu,hcost⟩ := quartic_ground_costs J
  refine ⟨u,g,hU,hu,?_⟩
  intro Ω _ P _ T b hT hb r hr hs hp
  exact moving_cost P hT hb u r hr hs hp (hcost _ (mul_nonneg hb hT.le))

end UV.MovingChargedDepth
