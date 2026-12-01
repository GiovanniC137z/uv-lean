import UV.NeutralTipTimeLaw
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Averaging the marked neutral one-hop law over the creation time.
The radius in the Maxwell chord is evaluated on the same radial history
that enters the subsequent Coulomb integral. -/

noncomputable section
namespace UV.SeamResummed
open MeasureTheory ProbabilityTheory Filter Set Real UV.NeutralTipMaxwell UV.NeutralTipCharge UV.OpticalPairVolume
open scoped Topology MeasureTheory

/-- A fixed marginal in almost every time slice is also the marginal of
the joint marked law. The observable may itself depend on the time. -/
theorem marked_common_marginal {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (τ : Measure ℝ) [IsProbabilityMeasure τ] (K : Kernel ℝ Ω) [IsMarkovKernel K]
    (f : ℝ × Ω → E) (mf : Measurable f) (ν : Measure E)
    (same : ∀ᵐ s ∂τ, (K s).map (fun x => f (s,x)) = ν) : (τ ⊗ₘ K).map f = ν := by
  ext v hv
  rw [Measure.map_apply mf hv, Measure.compProd_apply (mf hv)]
  have fibre (s : ℝ) :
      K s (Prod.mk s ⁻¹' (f ⁻¹' v)) = (K s).map (fun x => f (s,x)) v := by
    have m : Measurable (fun x => f (s,x)) := mf.comp measurable_prodMk_left
    exact (Measure.map_apply m hv).symm
  simp_rw [fibre]
  calc (∫⁻ s, (K s).map (fun x => f (s,x)) v ∂τ) = ∫⁻ _ : ℝ, ν v ∂τ := by
         apply lintegral_congr_ae
         filter_upwards [same] with s hs
         rw [hs]
       _ = ν v := by simp

abbrev NeutralHopSample (T : ℝ) := RadialHistory T × HeatStepSpace

/-- The first coordinate is evaluated at the marked time and the second
is the three-dimensional heat step in the lifted spatial plane. -/
def timedHop {T : ℝ} (p : ℝ × NeutralHopSample T) : ℝ × HeatStepSpace :=
  (p.2.1.val p.1, p.2.2)

theorem measurable_timedHop {T : ℝ} : Measurable (@timedHop T) := by
  have ce : Continuous (fun x : RadialHistory T × ℝ => x.1.val x.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have ev : Measurable (fun p : ℝ × NeutralHopSample T => p.2.1.val p.1) :=
    ce.measurable.comp (f := fun p : ℝ × NeutralHopSample T => (p.2.1,p.1))
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  exact ev.prodMk (measurable_snd.comp measurable_snd)

def timedPhysicalCost {T : ℝ} (d : ℝ) (p : ℝ × NeutralHopSample T) :=
  let z := sqrt (timedHop p).1 • (timedHop p).2
  cubicChord d (timedHop p) + coulombAfter (fun _ => d) ((2*π/d)^3) p.1 p.2.1 (fun _ => z)

/-- A Markov preparation can correlate the history and the endpoint heat
step differently in each slice. The marked marginal uses the actual r(s). -/
theorem marked_physical_charge {T d κ : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hk : 0 < κ)
    (τ : Measure ℝ) [IsProbabilityMeasure τ] (K : Kernel ℝ (NeutralHopSample T)) [IsMarkovKernel K]
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (nn : ∀ r, 0 < r → 0 ≤ ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {B ρ₀ : ℝ} (hB : 0 ≤ B) (h0 : 0 < ρ₀)
    (bounded : ∀ r, 0 < r → |ρ r| ≤ B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν]
    (hop : ∀ᵐ s ∂τ, (K s).map (fun x => timedHop (s,x)) = (quarticRadiusLaw ρ).prod (heatStepLaw κ))
    (rad : ∀ᵐ s ∂τ, (K s).map Prod.fst = neutralRadialLaw ν) :
    let μ := τ ⊗ₘ K
    let A := @timedPhysicalCost T d
    (∀ e : ℝ, Integrable (fun x => exp (-(e^2*A x))) μ) ∧
    (∀ k : ℕ, k ≤ 9 → iteratedDerivWithin k (fun u : ℝ => ∫ x, exp (-(u*A x)) ∂μ) (Ici 0) 0 =
      (-1:ℝ)^k*(∫ x,A x^k ∂μ)) ∧
    Tendsto (fun u : ℝ => ((∫ x,exp (-(u*A x)) ∂μ)-chargeMomentPolynomial μ A u) /
      (u^10*log (1/u))) (𝓝[>] 0) (𝓝 (chordConstant κ ρ₀/(Nat.factorial 9:ℝ))) ∧
    Tendsto (fun e : ℝ => ((∫ x,exp (-(e^2*A x)) ∂μ)-chargeMomentPolynomial μ A (e^2))/e^20)
      (𝓝[>] 0) atTop := by
  have mrad : Measurable (fun p : ℝ × NeutralHopSample T => p.2.1) := measurable_fst.comp measurable_snd
  exact physical_coulomb_twentieth_order (τ ⊗ₘ K) hd hk hT hρ nn hB h0 bounded tip timedHop
    measurable_timedHop (marked_common_marginal τ K timedHop measurable_timedHop _ hop)
    ν (fun p => p.2.1) mrad (marked_common_marginal τ K _ mrad _ rad) Prod.fst measurable_fst

/-- Positive one-hop slab integral in the squared electric charge u.
The Coulomb insertion uses r(t) after the creation time s. -/
def positiveSlabHop {T : ℝ} (d m : ℝ) (K : Kernel ℝ (NeutralHopSample T)) (u : ℝ) :=
  ∫ s in (0:ℝ)..T, slabWeight m T s * ∫ x, exp (-(u*timedPhysicalCost d (s,x))) ∂(K s)

/-- Exponentially weighted preparation on a finite slab. The mass
(1-exp(-2mT))/(2m) multiplies both the moment polynomial and the first
logarithmic coefficient. The kernel hypotheses concern only the two
physical marginals; the tail is derived for their joint marked law. -/
theorem time_averaged_one_hop_obstruction {T d κ m : ℝ} (hT : 0 < T) (hd : 0 < d)
    (hk : 0 < κ) (hm : 0 < m) (K : Kernel ℝ (NeutralHopSample T)) [IsMarkovKernel K]
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (nn : ∀ r, 0 < r → 0 ≤ ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {B ρ₀ : ℝ} (hB : 0 ≤ B) (h0 : 0 < ρ₀)
    (bounded : ∀ r, 0 < r → |ρ r| ≤ B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν]
    (hop : ∀ s ∈ Ioc 0 T, (K s).map (fun x => timedHop (s,x)) = (quarticRadiusLaw ρ).prod (heatStepLaw κ))
    (rad : ∀ s ∈ Ioc 0 T, (K s).map Prod.fst = neutralRadialLaw ν) :
    let μ := slabTimeLaw m T ⊗ₘ K
    let A := @timedPhysicalCost T d
    let P := fun u => slabMass m T * chargeMomentPolynomial μ A u
    (∀ u : ℝ, 0 ≤ u → positiveSlabHop d m K u = slabMass m T * ∫ x, exp (-(u*A x)) ∂μ) ∧
    (∀ k : ℕ, k ≤ 9 → iteratedDerivWithin k (positiveSlabHop d m K) (Ici 0) 0 =
      slabMass m T * ((-1:ℝ)^k * ∫ x, A x^k ∂μ)) ∧
    Tendsto (fun u : ℝ => (positiveSlabHop d m K u - P u)/(u^10*log (1/u))) (𝓝[>] 0)
      (𝓝 (slabMass m T * (chordConstant κ ρ₀/(Nat.factorial 9:ℝ)))) ∧
    Tendsto (fun e : ℝ => (positiveSlabHop d m K (e^2) - P (e^2))/e^20) (𝓝[>] 0) atTop := by
  intro μ A P
  letI := slab_time_probability hm hT
  have aeTime := ae_slab_time hm hT
  have mark := marked_physical_charge hT.le hd hk (slabTimeLaw m T) K hρ nn hB h0 bounded tip ν
    (aeTime.mono hop) (aeTime.mono rad)
  have idF (u : ℝ) (hu : 0 ≤ u) :
      positiveSlabHop d m K u = slabMass m T * ∫ x, exp (-(u*A x)) ∂μ := by
    have integr := mark.1 (sqrt u)
    rw [sq_sqrt hu] at integr
    rw [positiveSlabHop, slab_time_integral hm hT, Measure.integral_compProd integr]
  let L := fun u : ℝ => ∫ x, exp (-(u*A x)) ∂μ
  have jet (k : ℕ) : EqOn (iteratedDerivWithin k (positiveSlabHop d m K) (Ici 0))
      (fun u => slabMass m T * iteratedDerivWithin k L (Ici 0) u) (Ici 0) := by
    induction k with
    | zero => exact fun _ hu => idF _ hu
    | succ k ih =>
      intro u hu
      change iteratedDerivWithin (k+1) _ _ u = slabMass m T * iteratedDerivWithin (k+1) L _ u
      simp only [iteratedDerivWithin_succ]
      rw [derivWithin_congr ih (ih hu), derivWithin_const_mul_field]
  refine ⟨idF, ?_, ?_, ?_⟩
  · intro k h
    exact (jet k left_mem_Ici).trans (congrArg (slabMass m T * ·) (mark.2.1 k h))
  · apply (mark.2.2.1.const_mul (slabMass m T)).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [idF u (mem_Ioi.mp hu).le]
    dsimp only [P]
    ring
  · apply (mark.2.2.2.const_mul_atTop (slab_mass_pos hm hT)).congr
    intro e
    rw [idF _ (sq_nonneg e)]
    dsimp only [P]
    ring

end UV.SeamResummed
