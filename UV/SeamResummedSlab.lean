import UV.SeamResummedCubic
import UV.MarkedActionFactors
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Odd-hop slab amplitude with physical durations and Lebesgue integrals
over the strict ordered time chambers. The input kernel is the conditional
law of the nonnegative Maxwell-plus-Gauss cost at these physical times. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Set Filter Real ProbabilityTheory UV.MarkedRoot.OrderedAction UV.NeutralTipCharge
open scoped Topology NNReal Asymptotics

def hopTimes (T : ℝ) (h : ℕ) : Measure (Fin h → ℝ) :=
  (simplexLaw h).map (fun t => T • t)

instance (T : ℝ) (h : ℕ) : IsProbabilityMeasure (hopTimes T h) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

abbrev TimeCostKernel (h : ℕ) := Kernel (Fin h → ℝ) ℝ≥0

def costTransform (u : ℝ) (μ : Measure ℝ≥0) := ∫ x : ℝ≥0, exp (-(u*(x:ℝ))) ∂μ

private theorem transform_int (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun x : ℝ≥0 => exp (-(u*(x:ℝ)))) μ := by
  apply (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu x.2))

private theorem transform_le_one (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 ≤ u) :
    costTransform u μ ≤ 1 := by
  simpa [costTransform] using (integral_mono (transform_int μ hu) (integrable_const (μ:=μ) (1:ℝ))
    (fun x : ℝ≥0 => exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu x.2))))

def orderedHopTerm (g T u : ℝ) {h : ℕ} (K : TimeCostKernel h) :=
  |g|^h * ∫ s in (fun t : Fin h → ℝ => T • t) '' directionalOrderedSet h, costTransform u (K s)

def slabAmplitude (g T mT u : ℝ) (K : ∀ n, TimeCostKernel (2*n+1)) :=
  exp (-mT) * ∑' n, orderedHopTerm g T u (K n)

/-- Integration over the physical chamber accounts for the entire T^h/h!
weight; the remaining factor is a probability-law transform. -/
theorem ordered_hop_term {n : ℕ} (K : TimeCostKernel (2*n+1)) [IsMarkovKernel K]
    {T u : ℝ} (hT : 0 < T) (hu : 0 ≤ u) (g : ℝ) :
    orderedHopTerm g T u K = hopWeight (|g| * T) n * costTransform u (K ∘ₘ hopTimes T (2*n+1)) := by
  let σ := hopTimes T (2*n+1)
  have meas : Measurable (fun s => costTransform u (K s)) :=
    (show Measurable (fun x : ℝ≥0 => exp (-(u*(x:ℝ)))) by fun_prop).stronglyMeasurable.integral_kernel.measurable
  have avg : costTransform u (K ∘ₘ σ) = ∫ s, costTransform u (K s) ∂σ := by
    have hi := transform_int (K ∘ₘ σ) hu
    rw [Measure.comp_eq_comp_const_apply] at hi ⊢
    exact Kernel.integral_comp hi
  rw [orderedHopTerm, physical_simplex_integral hT, avg, hopWeight, mul_pow]
  have scale : Measurable (fun s : Fin (2*n+1) → ℝ => T • s) := by fun_prop
  rw [show σ = (simplexLaw (2*n+1)).map (fun s => T • s) from rfl,
    integral_map scale.aemeasurable meas.aestronglyMeasurable]
  ring

/-- The actual odd-hop chamber series converges absolutely at every real
nonnegative squared charge. -/
theorem ordered_series_summable {T u : ℝ} (hT : 0 < T) (hu : 0 ≤ u) (g : ℝ)
    (K : ∀ n, TimeCostKernel (2*n+1)) [∀ n, IsMarkovKernel (K n)] :
    Summable (fun n => ‖orderedHopTerm g T u (K n)‖) := by
  apply (hop_mass (|g| * T)).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [ordered_hop_term _ hT hu]
  have wt : 0 ≤ hopWeight (|g| * T) n := by unfold hopWeight; positivity
  have pos : 0 ≤ costTransform u (K n ∘ₘ hopTimes T (2*n+1)) :=
    integral_nonneg fun _ => (exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg wt pos)]
  exact mul_le_of_le_one_right wt (transform_le_one _ hu)

/-- The bounded real-charge transition, all ten right-jet entries, the
zero-charge mass and the first logarithm for the positive ordered series.
The fixed-time hypotheses are the conclusions of cubic_fixed_hop_bounds. -/
theorem ordered_slab_charge {g T D C : ℝ} (hg : g ≠ 0) (hT : 0 < T) (mT : ℝ)
    (K : ∀ n, TimeCostKernel (2*n+1)) [∀ n, IsMarkovKernel (K n)]
    (pointwise : ∀ n, ∀ᵐ τ ∂hopTimes T (2*n+1), Tendsto
      (fun t : ℝ => t^10 * (K n τ).real {x | t < (x:ℝ)}) atTop (𝓝 (((2*n+1:ℕ):ℝ)*D)))
    (budget : ∀ n, ∀ t : ℝ, 1 ≤ t → ∀ᵐ τ ∂hopTimes T (2*n+1),
      t^10 * (K n τ).real {x | t < (x:ℝ)} ≤ C*((2*n+1:ℕ):ℝ)^21) :
    let z := |g| * T
    let ν := oddLaw z (fun n => K n ∘ₘ hopTimes T (2*n+1))
    let mass := exp (-mT)*sinh z
    let F := fun u => slabAmplitude g T mT u K
    F 0 = mass ∧ (∀ u, 0 ≤ u → 0 ≤ F u ∧ F u ≤ mass) ∧
      (∀ k : ℕ, k ≤ 9 → iteratedDerivWithin k F (Ici 0) 0 =
        mass*((-1:ℝ)^k * ∫ x : ℝ≥0, (x:ℝ)^k ∂ν)) ∧
      Tendsto (fun u : ℝ => (F u-mass*chargeMomentPolynomial ν (fun x : ℝ≥0 => (x:ℝ)) u)/(u^10*log (1/u)))
        (𝓝[>] 0) (𝓝 (exp (-mT)*D*z*cosh z/(Nat.factorial 9:ℝ))) := by
  intro z ν mass F
  let μ := fun n => K n ∘ₘ hopTimes T (2*n+1)
  have hz : 0 < z := mul_pos (abs_pos.mpr hg) hT
  letI : IsProbabilityMeasure ν := odd_law_probability hz μ
  have av (n) := averaged_cost_law _ (K n) (2*n+1) (pointwise n) (budget n)
  have agree : EqOn F (fun u => mass*costTransform u ν) (Ici 0) := by
    intro u hu
    change exp (-mT)*(∑' n,orderedHopTerm g T u (K n)) = mass*costTransform u ν
    rw [show mass*costTransform u ν=exp (-mT)*∑' n,hopWeight z n*costTransform u (μ n) from odd_slab_laplace_sum hz mT μ hu]
    congr 1
    exact tsum_congr fun n => ordered_hop_term (K n) hT hu g
  have L := odd_slab_charge_log hz mT μ (fun n => (av n).1) (fun n => (av n).2)
  refine ⟨?_,fun u hu => (agree hu).symm ▸ L.1 u hu,?_,?_⟩
  · rw [agree (Set.left_mem_Ici : (0:ℝ) ∈ Ici 0)]
    simp [costTransform]
  · intro k hk
    rw [iteratedDerivWithin_congr (n:=k) agree (Set.left_mem_Ici : (0:ℝ) ∈ Ici 0)]
    exact odd_slab_charge_jet hz mT μ (fun n => (av n).1) (fun n => (av n).2) k hk
  · apply L.2.congr'
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with u hu
    rw [agree (show u ∈ Ici 0 from (show 0<u from hu).le)]
    rfl


/-- Source-law data at specified hop times. The radial pair measure is
allowed to depend on both times, as is its density bound. Independent
heat marks are attached only after the two radii have been sampled. -/
structure CubicHopSamples (Ω E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E]
    (d κ : ℝ) (ρ : ℝ → ℝ) (h : ℕ) where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  sample : Fin h → Ω → ℝ × HeatStepSpace
  measurable_sample : ∀ i, Measurable (sample i)
  stationary : ∀ i, law.map (sample i) = (quarticRadiusLaw ρ).prod (heatStepLaw κ)
  pairs : ∀ i j, i ≠ j →
    ∃ (radii : Measure (ℝ × ℝ)) (k : ℝ≥0),
      radii ≤ k • (quarticRadiusLaw flatProfile).prod (quarticRadiusLaw flatProfile) ∧
      law.map (fun ω => (sample i ω, sample j ω)) =
        (radii.prod ((heatStepLaw κ).prod (heatStepLaw κ))).map (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
  current : Fin h → Ω → E
  chord : ∀ i ω, halfEnergy (current i) ω = cubicChord d (sample i ω)


/-- Extend the shared chord-current samples by a correlated Gauss mark
with its moment budget and the resulting observable cost law. -/
structure CubicHopPreparation (Ω E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E]
    (d κ : ℝ) (ρ : ℝ → ℝ) (M : ℝ) (h : ℕ) (target : Measure ℝ≥0)
    extends CubicHopSamples Ω E d κ ρ h where
  gauss : Ω → ℝ
  gauss_nonneg : ∀ ω, 0 ≤ gauss ω
  gauss_integrable : Integrable (fun ω => gauss ω^11) law
  gauss_bound : (∫ ω, gauss ω^11 ∂law) ≤ M
  cost : Ω → ℝ≥0
  measurable_cost : Measurable cost
  energy : ∀ ω, (cost ω:ℝ) = halfEnergy (fun v => ∑ i, current i v) ω + gauss ω
  cost_law : law.map cost = target

private theorem positive_log_equivalent {R : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (L : Tendsto (fun u : ℝ => R u / (u^10*log (1/u))) (𝓝[>] 0) (𝓝 c)) :
    R ~[𝓝[>] 0] fun u => c*(u^10*log (1/u)) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).2
  · have H := L.div_const c
    rw [div_self hc.ne'] at H
    exact H.congr fun u => by dsimp; ring
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))] with u hu h1
  have vp : 0 < u := hu
  exact (mul_pos hc (mul_pos (pow_pos vp 10) (log_pos ((one_lt_div vp).2 h1)))).ne'

/-- With the path data of the slab, compute the logarithm after subtraction
of the Taylor polynomial formed directly from right derivatives of the
physical ordered-time series. The positive-slab Feynman–Kac
identification and radial heat-semigroup bounds enter through the
preparation. Neither an asymptotic nor a summed uniform bound is assumed. -/
theorem cubic_slab_charge {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {d κ g T ρ₀ B : ℝ} (hd : 0 < d) (hk : 0 < κ) (hg : g ≠ 0) (hT : 0 < T)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hn : ∀ r, 0 < r → 0 ≤ ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] (hB : 0 ≤ B)
    (bounded : ∀ r, 0 < r → |ρ r| ≤ B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (M mT : ℝ) (K : ∀ n, TimeCostKernel (2*n+1)) [∀ n, IsMarkovKernel (K n)]
    (source : ∀ n, ∀ᵐ τ ∂hopTimes T (2*n+1), Nonempty
      (CubicHopPreparation Ω E d κ ρ M (2*n+1) (K n τ))) :
    let F := fun u => slabAmplitude g T mT u K
    let P := fun u : ℝ => ∑ k ∈ Finset.range 10,
      iteratedDerivWithin k F (Ici 0) 0 * u^k / (k.factorial:ℝ)
    let z := |g| * T
    F 0 = exp (-mT)*sinh z ∧
    (∀ u, 0 ≤ u → 0 ≤ F u ∧ F u ≤ exp (-mT)*sinh z) ∧
    let c := exp (-mT)*chordConstant κ ρ₀*z*cosh z/(Nat.factorial 9:ℝ)
    Tendsto (fun u : ℝ => (F u-P u)/(u^10*log (1/u))) (𝓝[>] 0) (𝓝 c) ∧
    (0 < ρ₀ → (fun u => F u-P u) ~[𝓝[>] 0] fun u => c*(u^10*log (1/u))) := by
  intro F P z
  letI := heat_step_probability hk
  obtain ⟨C,est⟩ := cubic_fixed_hop_bounds (Ω:=Ω) (E:=E) hd hk hρ hn hB bounded tip M
  have atTimes (n) : ∀ᵐ τ ∂hopTimes T (2*n+1),
      Tendsto (fun t : ℝ => t^10 * (K n τ).real {x | t < (x:ℝ)}) atTop (𝓝 (((2*n+1:ℕ):ℝ)*chordConstant κ ρ₀)) ∧
      ∀ t : ℝ, 1 ≤ t → t^10 * (K n τ).real {x | t < (x:ℝ)} ≤ C*((2*n+1:ℕ):ℝ)^21 := by
    filter_upwards [source n] with τ hprep
    obtain ⟨p⟩ := hprep
    letI := p.probability
    have h := est p.law (2*n+1) (by omega) p.sample p.current p.gauss p.measurable_sample p.stationary (by
      intro i j ij
      obtain ⟨r,k,bd,eq⟩ := p.pairs i j ij
      exact ⟨k, eq ▸ marked_pair_domination _ _ r k bd⟩) p.chord p.gauss_nonneg p.gauss_integrable p.gauss_bound
    have ev (t : ℝ) : (K n τ).real {x | t < (x:ℝ)} =
        p.law.real {ω | t < halfEnergy (fun v => ∑ i, p.current i v) ω + p.gauss ω} := by
      conv_lhs => rw [←p.cost_law]
      rw [map_measureReal_apply (μ:=p.law) (s:={x : ℝ≥0 | t < (x:ℝ)}) p.measurable_cost (measurableSet_lt measurable_const measurable_subtype_coe)]
      congr 1
      ext ω
      exact congrArg (t < ·) (p.energy ω) |>.to_iff
    simp_rw [ev]
    exact h
  obtain ⟨mass,bd,jet,limit⟩ := ordered_slab_charge hg hT mT K
    (fun n => (atTimes n).mono fun _ x => x.1) (fun n t ht => (atTimes n).mono fun _ x => x.2 t ht)
  refine ⟨mass, bd, ?_⟩
  intro c
  have L : Tendsto (fun u : ℝ => (F u-P u)/(u^10*log (1/u))) (𝓝[>] 0) (𝓝 c) := by
    apply limit.congr
    intro u
    congr 2
    dsimp [P,chargeMomentPolynomial]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have eq := jet k (by have := Finset.mem_range.mp hk; omega)
    change _ = iteratedDerivWithin k (fun u => slabAmplitude g T mT u K) (Ici 0) 0 * _ / _
    rw [eq, neg_eq_neg_one_mul u, mul_pow]
    ring
  refine ⟨L, fun htip => positive_log_equivalent ?_ L⟩
  dsimp [c,z,chordConstant]
  positivity

end UV.SeamResummed
