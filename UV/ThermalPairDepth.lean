import UV.ThermalFockTrace
import Mathlib.Data.Finsupp.Encodable
import UV.ThermalPairPhotonWeight
import UV.Convergence
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The common-depth partition and spectral mixture in the pair-current model.
All energy levels in the compared thermal traces have the same enumeration,
including multiplicities. -/

noncomputable section
namespace UV.ThermalPair
open MeasureTheory MeasureTheory.Measure Real Set Filter
open scoped ENNReal Topology

/-- Boltzmann comparison with the free fermion and half-speed photon reference.
The energy cost is computed before taking the sum over the levels. -/
theorem depth_trace_comparison {ι : Type*} [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (F H : ι → ℝ) (cost : ℝ) (hf : Summable (fun i => exp (-β*F i)))
    (h : ∀ i, F i - cost ≤ H i) :
    Summable (fun i => exp (-β*H i)) ∧ 0 < ∑' i, exp (-β*H i) ∧
      (∑' i, exp (-β*H i)) ≤ (∑' i, exp (-β*F i))*exp (β*cost) := by
  have bound (i) : exp (-β*H i) ≤ exp (-β*F i)*exp (β*cost) := by
    rw [← exp_add, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (h i) hβ.le]
  have hs := hf.mul_right (exp (β*cost))
  have hi := hs.of_nonneg_of_le (fun _ => (exp_pos _).le) bound
  exact ⟨hi, hi.tsum_pos (fun _ => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _),
    (hi.tsum_le_tsum bound hs).trans_eq tsum_mul_right⟩

/-- The preparation may be an arbitrary integrable density away from the tip.
A strict margin at the tip integrates every finite inverse-power insertion. -/
theorem thermal_depth_moments {A B C δ Z₀ : ℝ} (hmargin : B < A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hZ₀ : 0 ≤ Z₀) (w Z : ℝ → ℝ)
    (hw : IntegrableOn w (Ioc 0 1)) (hw0 : ∀ r ∈ Ioc 0 1, 0 ≤ w r)
    (htip : ∀ r ∈ Ioc 0 1, r ≤ δ → w r ≤ C*r^4*exp (-A/r^3))
    (hZm : Measurable Z) (hZ : ∀ r ∈ Ioc 0 1, 0 ≤ Z r ∧ Z r ≤ Z₀*exp (B/r^3)) (n : ℕ) :
    IntegrableOn (fun r => w r * Z r * r⁻¹^n) (Ioc 0 1) := by
  let K := C*Z₀*((n.factorial:ℝ)/(A-B)^n)
  let M := Z₀*exp (B/δ^3)*δ⁻¹^n
  have hgap := sub_pos.mpr hmargin
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hc : IntegrableOn (fun _ : ℝ => K) (Ioc 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply (hc.add (hw.const_mul M)).mono'
    ((hw.aestronglyMeasurable.mul hZm.aestronglyMeasurable).mul (measurable_id.inv.pow_const n).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hp := hr.1
  have hw' := hw0 r hr
  obtain ⟨hZ',hbound⟩ := hZ r hr
  change ‖w r * Z r * r⁻¹^n‖ ≤ K + M*w r
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw' hZ') (pow_nonneg (inv_nonneg.mpr hp.le) _))]
  by_cases hd : r ≤ δ
  · have hi : 1 ≤ r⁻¹ := (one_le_inv₀ hp).mpr hr.2
    have hpow : r⁻¹ ≤ (r^3)⁻¹ := by
      rw [← inv_pow]
      exact le_self_pow₀ hi (by decide)
    have htipbound := mul_le_mul (htip r hr hd) hbound hZ' (by positivity)
    have e : exp (-A/r^3)*exp (B/r^3) = exp (-((A-B)*(r^3)⁻¹)) := by
      rw [← exp_add]; congr 1; ring
    have first : w r * Z r ≤ C*Z₀*exp (-((A-B)*(r^3)⁻¹)) := by
      calc
        _ ≤ (C*r^4*exp (-A/r^3))*(Z₀*exp (B/r^3)) := htipbound
        _ = (C*Z₀)*(exp (-A/r^3)*exp (B/r^3))*r^4 := by ring
        _ ≤ _ := by rw [e]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hr.2)
    have last := UV.pow_mul_exp_neg_le (sub_pos.mpr hmargin) (inv_nonneg.mpr (pow_nonneg hp.le 3)) n
    apply le_add_of_le_of_nonneg _ (mul_nonneg hM hw')
    calc
      _ ≤ (C*Z₀*exp (-((A-B)*(r^3)⁻¹)))*((r^3)⁻¹)^n :=
        mul_le_mul first (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hpow _) (by positivity) (by positivity)
      _ = (C*Z₀)*(((r^3)⁻¹)^n*exp (-((A-B)*(r^3)⁻¹))) := by ring
      _ ≤ K := mul_le_mul_of_nonneg_left last (mul_nonneg hC hZ₀)
  · have hdr := (lt_of_not_ge hd).le
    have hB' : B/r^3 ≤ B/δ^3 := div_le_div_of_nonneg_left hB (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hdr _)
    have hinv := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (inv_anti₀ hδ hdr) n
    apply le_add_of_nonneg_of_le hK
    calc
      _ ≤ (w r*(Z₀*exp (B/δ^3)))*δ⁻¹^n :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hB') hZ₀)) hw')
          hinv (by positivity) (by positivity)
      _ = _ := by dsimp [M]; ring

/-- The unrestricted countable trace has a measurable extended-real sum,
whose real value agrees with the ordinary Boltzmann sum at every positive depth. -/
def traceAt {ι : Type*} (β : ℝ) (E : ℝ → ι → ℝ) (r : ℝ) :=
  (∑' i, ENNReal.ofReal (exp (-β*E r i))).toReal

/-- A single normalized law for all spectral probes. -/
def weightedDepth (w Z : ℝ → ℝ) : Measure ℝ :=
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let W := fun r => w r*Z r
  (ENNReal.ofReal (∫ r, W r ∂μ))⁻¹ • μ.withDensity (fun r => ENNReal.ofReal (W r))

/-- Normalize a countable interacting trace with the stated finite depth cost.
All inverse-power insertions use the same probability law. -/
theorem thermal_partition_from_trace {ι : Type*} [Countable ι] [Nonempty ι]
    {β D A C δ g : ℝ} (hβ : 0<β) (hD : 0<D) (hA : 0<A)
    (hg : |g| < sqrt (A/(β*D))) (hC : 0≤C) (hδ : 0<δ)
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ioc 0 1)) (hw0 : ∀ r ∈ Ioc 0 1, 0≤w r)
    (hw1 : ∫ r in Ioc 0 1, w r = 1)
    (htip : ∀ r ∈ Ioc 0 1, r≤δ → w r ≤ C*r^4*exp (-A/r^3))
    {Z₀ : ℝ} (hZ₀ : 0≤Z₀) (E : ℝ → ι → ℝ) (hE : ∀ i, Measurable (fun r => E r i))
    (hcost : ∀ r ∈ Ioc 0 1, Summable (fun i => exp (-β*E r i)) ∧
      (∑' i, exp (-β*E r i)) ≤ Z₀*exp (β*(D*g^2/r^3))) :
    let Z := traceAt β E
    (∀ r ∈ Ioc 0 1, Z r = ∑' i, exp (-β*E r i)) ∧
    (∀ n : ℕ, IntegrableOn (fun r => w r*Z r*r⁻¹^n) (Ioc 0 1)) ∧
    0 < (∫ r in Ioc 0 1, w r*Z r) ∧ IsProbabilityMeasure (weightedDepth w Z) := by
  intro Z
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let B := β*D*g^2
  have hB : 0≤B := by dsimp [B]; positivity
  have hgap : B<A := by
    have hs := (sq_lt_sq' (by linarith [abs_nonneg g] : -sqrt (A/(β*D)) < |g|) hg)
    rw [sq_abs,sq_sqrt (by positivity)] at hs
    have := (lt_div_iff₀ (mul_pos hβ hD)).mp hs
    dsimp [B]; linarith only [this]
  have hZm : Measurable Z := Measurable.ennreal_toReal (Measurable.ennreal_tsum (fun i =>
    (Real.measurable_exp.comp (measurable_const.mul (hE i))).ennreal_ofReal))
  have htrace (r : ℝ) (hr : r∈Ioc 0 1) :
      Z r = ∑' i, exp (-β*E r i) := by
    have hs := (hcost r hr).1
    dsimp [Z,traceAt]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) hs,
      ENNReal.toReal_ofReal (tsum_nonneg (fun i => (exp_pos _).le))]
  have hz (r : ℝ) (hr : r∈Ioc 0 1) : 0<Z r ∧ Z r ≤ Z₀ * exp (B/r^3) := by
    obtain ⟨sum,hb⟩ := hcost r hr
    have hz := sum.tsum_pos (fun _ => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _)
    rw [htrace r hr]
    exact ⟨hz,hb.trans_eq (by dsimp [B]; congr 2; ring)⟩
  have moments := thermal_depth_moments hgap hB hC hδ hZ₀
    w Z hw hw0 htip hZm (fun r hr => ⟨(hz r hr).1.le,(hz r hr).2⟩)
  let W := fun r => w r*Z r
  have hi : Integrable W μ := by simpa [W,μ] using moments 0
  have w0 : 0 ≤ᵐ[μ] w := (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => hw0 r hr)
  have W0 : 0 ≤ᵐ[μ] W := w0.mono fun r hr => mul_nonneg hr ENNReal.toReal_nonneg
  have hpos : 0 < ∫ r, W r ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae W0 hi).mpr
    have same : Function.support W =ᵐ[μ] Function.support w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      apply propext
      change (w r*Z r≠0) ↔ w r≠0
      simp [(hz r hr).1.ne']
    rw [measure_congr same]
    exact (integral_pos_iff_support_of_nonneg_ae w0 hw).mp (hw1 ▸ zero_lt_one)
  refine ⟨htrace,moments,hpos,⟨?_⟩⟩
  change _ * (μ.withDensity (fun r => ENNReal.ofReal (W r))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi W0]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- The small-coupling interval comes from an eigenvalue comparison including
multiplicities with a trace-class free reference. The same thermal weight
controls every finite inverse power after integrating the common radius. -/
theorem thermal_partition {ι : Type*} [Countable ι] [Nonempty ι]
    {β D A C δ g : ℝ} (hβ : 0<β) (hD : 0<D) (hA : 0<A)
    (hg : |g| < sqrt (A/(β*D))) (hC : 0≤C) (hδ : 0<δ)
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ioc 0 1)) (hw0 : ∀ r ∈ Ioc 0 1, 0≤w r)
    (hw1 : ∫ r in Ioc 0 1, w r = 1)
    (htip : ∀ r ∈ Ioc 0 1, r≤δ → w r ≤ C*r^4*exp (-A/r^3))
    (F : ι → ℝ) (E : ℝ → ι → ℝ) (hE : ∀ i, Measurable (fun r => E r i))
    (hf : Summable (fun i => exp (-β*F i)))
    (hcomp : ∀ r ∈ Ioc 0 1, ∀ i, F i - D*g^2/r^3 ≤ E r i) :
    let Z := traceAt β E
    (∀ r ∈ Ioc 0 1, Z r = ∑' i, exp (-β*E r i)) ∧
    (∀ n : ℕ, IntegrableOn (fun r => w r*Z r*r⁻¹^n) (Ioc 0 1)) ∧
    0 < (∫ r in Ioc 0 1, w r*Z r) ∧ IsProbabilityMeasure (weightedDepth w Z) := by
  apply thermal_partition_from_trace hβ hD hA hg hC hδ w hw hw0 hw1 htip
    (tsum_nonneg (fun i => (exp_pos (-β*F i)).le)) E hE
  intro r hr
  obtain ⟨sum,_,bound⟩ := depth_trace_comparison hβ F (E r) _ hf (hcomp r hr)
  exact ⟨sum,bound⟩

/-- The measured, vacuum-weighted spectral law. The sampled oscillator
identities are those of the same unit transverse mode at each depth.
Their first two sum rules and the finite-energy fraction pass to its mixture. -/
theorem common_depth_photon_weight (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ρ : ℝ → Measure ℝ) (hρ : AEMeasurable ρ ν) {β k : ℝ} (hβ : 0<β) (hk : k≠0)
    (hs : ∀ᵐ r ∂ν, ∀ᵐ s ∂ρ r, 0<s)
    (h : ∀ᵐ r ∂ν, let x := fun n : ℕ => ((2*π/β)*(n+1))^2
      ∃ (c : ℝ) (χ M : ℕ → ℝ), Tendsto χ atTop (𝓝 0) ∧
        (∀ n, Integrable (fun s => (x n+s)⁻¹) (ρ r)) ∧
        (∀ n, (x n+k^2)*(∫ s, (x n+s)⁻¹ ∂ρ r) = 1-c*M n) ∧
        (∀ n, (x n+k^2)*M n = -c*χ n)) :
    let η := ν.bind ρ
    η univ = 1 ∧ Integrable (fun s : ℝ => s) η ∧ (∫ s, s ∂η) = k^2 ∧
      ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ η.real (Ioc 0 (Λ^2*k^2)) := by
  intro η
  obtain ⟨hx,hm,ht⟩ := matsubara_samples hβ
  have fibres : ∀ᵐ r ∂ν, (ρ r) univ = 1 ∧ Integrable (fun s : ℝ => s) (ρ r) ∧
      (∫ s, s ∂ρ r)=k^2 ∧ ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ (ρ r).real (Ioc 0 (Λ^2*k^2)) := by
    filter_upwards [hs,h] with r hr hd
    obtain ⟨c,χ,M,hχ,hi,hA,hJ⟩ := hd
    exact sampled_weight (ρ r) k c hk hr _ χ M hx hm ht hi hχ hA hJ
  have mass : η univ = 1 := by
    rw [show η=ν.bind ρ from rfl,bind_apply MeasurableSet.univ hρ]
    calc
      _ = ∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂ν := lintegral_congr_ae (fibres.mono fun _ hr => hr.1)
      _ = _ := by simp
  letI : IsProbabilityMeasure η := ⟨mass⟩
  have mom : ∫⁻ s, ENNReal.ofReal s ∂η = ENNReal.ofReal (k^2) := by
    rw [show η=ν.bind ρ from rfl,lintegral_bind (f := fun s : ℝ => ENNReal.ofReal s) hρ measurable_id.ennreal_ofReal.aemeasurable]
    calc
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal (k^2) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [fibres,hs] with r hr hpos
        rw [← ofReal_integral_eq_lintegral_ofReal hr.2.1 (hpos.mono fun _ h' => h'.le),hr.2.2.1]
      _ = _ := by simp
  have nonneg : 0 ≤ᵐ[η] (fun s : ℝ => s) := by
    change ∀ᵐ s ∂η, 0≤s
    rw [ae_iff]
    change (ν.bind ρ) {s : ℝ | ¬ 0≤s} = 0
    have hb : MeasurableSet {s : ℝ | ¬0≤s} := (measurableSet_le measurable_const measurable_id).compl
    rw [bind_apply hb hρ]
    calc
      _ = ∫⁻ _ : ℝ, (0:ℝ≥0∞) ∂ν := by
        exact lintegral_congr_ae (hs.mono fun r hr => ae_iff.mp (hr.mono fun _ h' => h'.le))
      _ = 0 := by simp
  have hi : Integrable (fun s : ℝ => s) η :=
    (lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable nonneg).mp
      (mom ▸ ENNReal.ofReal_ne_top)
  refine ⟨mass,hi,?_,?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae nonneg measurable_id.aestronglyMeasurable,mom,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  · intro Λ hΛ
    let l := 1-(Λ^2)⁻¹
    let I := Ioc 0 (Λ^2*k^2)
    have bound : ENNReal.ofReal l ≤ η I := by
      rw [show η=ν.bind ρ from rfl,bind_apply measurableSet_Ioc hρ]
      calc
        _ = ∫⁻ _ : ℝ, ENNReal.ofReal l ∂ν := by simp
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [fibres] with r hr
          letI : IsProbabilityMeasure (ρ r) := ⟨hr.1⟩
          exact (ENNReal.ofReal_le_ofReal (hr.2.2.2 Λ hΛ)).trans_eq (ofReal_measureReal (measure_ne_top (ρ r) I))
    have hl : 0≤l := sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hΛ.le))
    exact (ENNReal.toReal_ofReal hl).symm.trans_le (ENNReal.toReal_mono (measure_ne_top η I) bound)

/-- The full torus comparison of the manuscript uses the massive Fermi and
half-speed transverse Maxwell occupations. The interacting eigenlevels are
indexed with multiplicities by a matching enumeration of these occupations.
Here D is the form-bound coefficient C V κ⁻³. -/
theorem pair_current_thermal_state {d m β D A C δ g k : ℝ} (hd : 0<d) (hm : 0<m)
    (hβ : 0<β) (hD : 0<D) (hA : 0<A) (hg : |g|<sqrt (A/(β*D))) (hk : 0<k)
    (hC : 0≤C) (hδ : 0<δ) (w : ℝ → ℝ)
    (hw : IntegrableOn w (Ioc 0 1)) (hw0 : ∀ r∈Ioc 0 1, 0≤w r) (hw1 : ∫ r in Ioc 0 1, w r = 1)
    (htip : ∀ r∈Ioc 0 1, r≤δ → w r≤C*r^4*exp (-A/r^3))
    (E : ℝ → FreeOccupation → ℝ) (hE : ∀ i, Measurable (fun r => E r i))
    (hcomp : ∀ r∈Ioc 0 1, ∀ i, freeEnergy d m i - D*g^2/r^3 ≤ E r i)
    (ρ : ℝ → Measure ℝ) (hρ : Measurable ρ) (hs : ∀ r∈Ioc 0 1, ∀ᵐ s ∂ρ r, 0<s)
    (h : ∀ r∈Ioc 0 1, let x := fun n : ℕ => ((2*π/β)*(n+1))^2
      let c := g*k*exp (-r*k)
      ∃ (χ M : ℕ → ℝ), Tendsto χ atTop (𝓝 0) ∧
        (∀ n, Integrable (fun s => (x n+s)⁻¹) (ρ r)) ∧
        (∀ n, (x n+k^2)*(∫ s, (x n+s)⁻¹ ∂ρ r)=1-c*M n) ∧
        (∀ n, (x n+k^2)*M n = -c*χ n)) :
    let Z := traceAt β E
    let ν := weightedDepth w Z
    let η := ν.bind ρ
    (∀ r∈Ioc 0 1, Z r=∑' i, exp (-β*E r i)) ∧
      (∀ n : ℕ, IntegrableOn (fun r => w r*Z r*r⁻¹^n) (Ioc 0 1)) ∧
      0<(∫ r in Ioc 0 1, w r*Z r) ∧ IsProbabilityMeasure ν ∧
      η univ=1 ∧ Integrable (fun s : ℝ => s) η ∧ (∫ s, s ∂η)=k^2 ∧
        ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ η.real (Ioc 0 (Λ^2*k^2)) := by
  intro Z ν η
  obtain ⟨ident,moments,positive,prob⟩ := thermal_partition hβ hD hA hg hC hδ w hw hw0 hw1 htip
    (freeEnergy d m) E hE (free_reference_gibbs hd hm hβ) hcomp
  letI : IsProbabilityMeasure ν := prob
  have support : ∀ᵐ r ∂ν, r∈Ioc 0 1 := by
    apply Measure.ae_smul_measure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  refine ⟨ident,moments,positive,prob,
    common_depth_photon_weight ν ρ hρ.aemeasurable hβ hk.ne' (support.mono hs) ?_⟩
  filter_upwards [support] with r hr
  obtain ⟨χ,M,hχ⟩ := h r hr
  exact ⟨g*k*exp (-r*k),χ,M,hχ⟩

end UV.ThermalPair
