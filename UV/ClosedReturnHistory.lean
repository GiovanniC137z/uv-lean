import UV.ClosedReturnEndpointLaw

/-! Transfer from observed endpoints to the entire positive history law.
The correlated Gaussian vectors and the integrated Gauss energy may depend
on the whole history. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set Filter MeasureTheory MeasureTheory.Measure UV.NeutralTipMaxwell UV.NeutralTipCharge UV.SectorPlane
open scoped Topology ENNReal

def endpointFloor (d u₀ r : ℝ) (y : Spatial) : ℝ :=
  max 0 ((heatChord d ((2*π/d)^3) r y - reverseCoefficient d u₀ y*r)/2)

private theorem floor_limit {d : ℝ} (hd : 0<d) (u₀ : ℝ) (y : Spatial) :
    Tendsto (fun r => sqrt r*endpointFloor d u₀ r y) (𝓝[>] 0) (𝓝 (‖y‖/(32*π))) := by
  have z : Tendsto (fun r : ℝ => sqrt r*(reverseCoefficient d u₀ y*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun r : ℝ => sqrt r*(reverseCoefficient d u₀ y*r)) by fun_prop).continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have t := (tendsto_const_nhds (x:=(0:ℝ))).max (((early_limit hd y).sub z).div_const 2)
  convert t using 1
  · funext r
    simp only [endpointFloor,mul_max_of_nonneg _ _ (sqrt_nonneg r),mul_zero,←mul_div_assoc,mul_sub]
  · congr 1
    rw [sub_zero,max_eq_right (by positivity)]
    ring

theorem endpoint_floor_le {B : Type*} [SeminormedAddCommGroup B] {d u₀ r u : ℝ}
    (hd : 0<d) (hu : 0<u₀) (hr : 0≤r) (band : u∈Icc u₀ 1) (y : Spatial)
    (a b : B) (g : ℝ) (hg : 0≤g)
    (ea : ‖a‖^2/2=heatChord d ((2*π/d)^3) r y)
    (eb : ‖b‖^2=variance (fun _ => d) ((2*π/d)^3) u (-(sqrt r • y))) :
    endpointFloor d u₀ r y ≤ ‖a+b‖^2/2+g := by
  apply max_le (by positivity)
  have t : ‖a‖≤‖a+b‖+‖b‖ := by simpa using norm_sub_le (a+b) b
  have late := reverse_chord_estimate hd hu y r hr u band
  rw [←eb] at late
  rw [←ea]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) t 2,sq_nonneg (‖a+b‖-‖b‖),late,hg]

private theorem floor_measurable {Z : Type*} [MeasurableSpace Z] {d u₀ : ℝ} (hd : 0<d)
    {xy : Z → Spatial × Spatial} (mxy : Measurable xy) :
    Measurable (fun z : Z×ℝ => endpointFloor d u₀ z.2 (xy z.1).2) := by
  have h := (heat_chord_measurable hd (show 0<(2*π/d)^3 by positivity)).comp
    (measurable_snd.prodMk (mxy.comp measurable_fst).snd)
  unfold endpointFloor reverseCoefficient
  exact measurable_const.max (((h.sub (by fun_prop)).div_const 2))

set_option maxHeartbeats 1400000 in
/-- A positive restricted marginal for the early tip gives infinite moments
on the history space. No conditional independence is imposed on the two
Wilson phases, the late depth, or the Gauss term. -/
theorem history_moments_of_floor {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    (ξ : Measure Z) [SFinite ξ] (positive : ξ univ ≠ 0)
    (ν : Measure Ω) (read : Ω → Z×ℝ) (mr : Measurable read)
    {d t u₀ c : ℝ} (hd : 0<d) (ht : 0<t) (hc : 0<c)
    (b : TransverseMode d) (xy : Z → Spatial × Spatial) (mxy : Measurable xy)
    (seen : ∀ᵐ z ∂ξ, xy z ∈ probeRegion b)
    (dom : (ξ.prod (volume.restrict (Ioo 0 t))).withDensity
      (fun z => ENNReal.ofReal (c*(z.2^4*neutralChargeDensity z.2))) ≤ ν.map read)
    (Y : Ω → ℝ)
    (cmp : ∀ᵐ ω ∂ν, endpointFloor d u₀ (read ω).2 (xy (read ω).1).2 ≤ Y ω) :
    let L ω := measuredChord b (xy (read ω).1).1 (xy (read ω).1).2 (read ω).2
    ¬ Integrable (fun ω => Y ω^10) ν ∧ ¬ Integrable (fun ω => L ω^2*Y ω^12) ν := by
  intro L
  let F (z : Z×ℝ) := endpointFloor d u₀ z.2 (xy z.1).2
  let P (z : Z×ℝ) := measuredChord b (xy z.1).1 (xy z.1).2 z.2
  have mF : Measurable F := floor_measurable hd mxy
  have mP : Measurable P := (measured_chord_continuous b).measurable.comp
    ((mxy.comp measurable_fst).prodMk measurable_snd)
  have f0 (z) : 0≤F z := le_max_left ..
  have transfer (W : Z×ℝ → ℝ) (mW : Measurable W) (n : ℕ)
      (ok : Integrable (fun ω => W (read ω)*Y ω^n) ν) :
      ∀ᵐ z ∂ξ, IntegrableOn (fun r => r^4*neutralChargeDensity r*(W (z,r)*F (z,r)^n)) (Ioo 0 t) := by
    let f := fun z => W z*F z^n
    have mf : Measurable f := mW.mul (mF.pow_const _)
    have small : Integrable (f ∘ read) ν := ok.mono ((mf.comp mr).aestronglyMeasurable) (cmp.mono fun ω h => by
      change ‖W _*F _^n‖ ≤ ‖W _*Y _^n‖
      simp only [norm_mul,norm_pow,Real.norm_of_nonneg (f0 _),Real.norm_of_nonneg ((f0 _).trans h)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (f0 _) h n) (norm_nonneg _))
    have pulled := ((integrable_map_measure mf.aestronglyMeasurable mr.aemeasurable).mpr small).mono_measure dom
    let D := fun z : Z×ℝ => c*(z.2^4*neutralChargeDensity z.2)
    have mD : Measurable D := measurable_const.mul ((measurable_snd.pow_const 4).mul (neutral_density_data.2.1.comp measurable_snd))
    have plain := (integrable_withDensity_iff_integrable_smul' mD.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp pulled
    have radial := (plain.const_mul c⁻¹).prod_right_ae
    apply radial.mono; intro z hz
    apply hz.congr; apply ae_of_all; intro r
    change c⁻¹*((ENNReal.ofReal (D (z,r))).toReal*(W (z,r)*F (z,r)^n))=_
    rw [ENNReal.toReal_ofReal (show 0≤D (z,r) from mul_nonneg hc.le (mul_nonneg (by positivity) (neutral_density_data.2.2.1 r)))]
    dsimp [D]; field_simp
  have fiber (z) (vis : xy z ∈ probeRegion b) := separated_radial_moments ht b (xy z).1 (xy z).2 vis
    (fun r => F (z,r)) (show 0<‖(xy z).2‖/(64*π) by
      have hn : (xy z).2 ≠ 0 := by intro e; simp [probeRegion,e] at vis
      exact div_pos (norm_pos_iff.mpr hn) (by positivity))
    (((floor_limit hd u₀ (xy z).2).eventually_const_lt (show ‖(xy z).2‖/(64*π)<‖(xy z).2‖/(32*π) by
      have hn : (xy z).2 ≠ 0 := by intro e; simp [probeRegion,e] at vis
      have hpos := norm_pos_iff.mpr hn
      apply div_lt_div_of_pos_left hpos (by positivity) (by linarith [Real.pi_pos]))).mono fun _ h => h.le)
  constructor
  · intro h
    have pass := transfer (fun _ => 1) measurable_const 10 (by simpa using h)
    obtain ⟨z,_,bad⟩ := exists_mem_of_measure_ne_zero_of_ae positive (ae_restrict_of_ae (seen.and pass))
    exact (fiber z bad.1).1 (by simpa using bad.2)
  · intro h
    have pass := transfer (fun z => P z^2) (mP.pow_const 2) 12 h
    obtain ⟨z,_,bad⟩ := exists_mem_of_measure_ne_zero_of_ae positive (ae_restrict_of_ae (seen.and pass))
    exact (fiber z bad.1).2 (by simpa [P,F,mul_assoc] using bad.2)

end UV.ClosedReturn
