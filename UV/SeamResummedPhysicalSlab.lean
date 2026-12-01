import UV.NeutralTipCoulombModes
import UV.SeamResummedSlab

/-! The fixed-hopping neutral comparison on the cubic torus with its actual
Gauss energy, including the two self energies. Every ordered set of hop
times observes the same neutral radial history law. -/
noncomputable section
namespace UV.SeamResummed
open Set Filter MeasureTheory Real ProbabilityTheory UV.SectorPlane
open UV.OpticalPairVolume UV.NeutralTipCharge UV.NeutralTipMaxwell
open scoped Topology NNReal Asymptotics

private def cubicVolume (d : ℝ) := (2*π/d)^3

/-- The Coulomb integral runs over the entire slab since there is an active
charge and a spectator from preparation to detection. The lift of their
relative position can depend jointly on the marked configuration and time. -/
def physicalGauss {Ω : Type*} {T : ℝ} (d : ℝ) (r : Ω → RadialHistory T)
    (z : Ω × ℝ → Spatial) (ω : Ω) :=
  coulombAfter (fun _ => d) (cubicVolume d) 0 (r ω) (fun t => z (ω,t))

theorem physical_gauss_eq_full_slab {Ω : Type*} {T : ℝ} (hT : 0 ≤ T) (d : ℝ)
    (r : Ω → RadialHistory T) (z : Ω × ℝ → Spatial) (ω : Ω) :
    physicalGauss d r z ω = ∫ t in (0:ℝ)..T,
      coulombEnergy (fun _ => d) ((2*π/d)^3) ((r ω).val t) (z (ω,t)) :=
  coulomb_after_eq_interval ⟨le_rfl,hT⟩ _ _ _ _

/-- The constants in this common moment budget depend only on the common
radial marginal, the cubic volume and spacing, and the chosen order. -/
def physicalGaussBudget {T : ℝ} (d : ℝ) (ν : Measure (RadialHistory T)) (k : ℕ) :=
  (k.factorial:ℝ) * ∫ r, exp (coulombClock (26/(cubicVolume d * d^3)) r) ∂neutralRadialLaw ν

theorem physical_gauss_moments {Ω : Type*} [MeasurableSpace Ω] {T d : ℝ}
    (hT : 0 ≤ T) (hd : 0 < d) (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν]
    (μ : Measure Ω) (r : Ω → RadialHistory T) (mr : Measurable r)
    (common : μ.map r = neutralRadialLaw ν) (z : Ω × ℝ → Spatial) (mz : Measurable z) (k : ℕ) :
    (∀ ω, 0 ≤ physicalGauss d r z ω) ∧ Integrable (fun ω => physicalGauss d r z ω^k) μ ∧
      (∫ ω, physicalGauss d r z ω^k ∂μ) ≤ physicalGaussBudget d ν k := by
  have vpos : 0 < cubicVolume d := by unfold cubicVolume; positivity
  have bound (ω) := coulomb_after_clock hT hd (δ:=fun _ => d) (fun _ => le_rfl) vpos 0 (r ω)
    (fun t => z (ω,t)) (mz.comp measurable_prodMk_left)
  exact ⟨fun ω => (bound ω).1, uniform_gauss_moments hT ν _ k μ r mr common _
    (measurable_coulomb_after hT _ _ r z measurable_const mr mz)
    (ae_of_all _ fun ω => (bound ω).1) (ae_of_all _ fun ω => (bound ω).2)⟩

/-- The remaining model-to-path data at fixed times. The radius of each
heat mark is evaluated on the same path that enters the electric energy.
Its time-dependent radial pair law, transverse current realization and
measurable total cost are supplied by the physical preparation. -/
structure PhysicalCubicHopPreparation (Ω E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E]
    (d κ T : ℝ) (ρ : ℝ → ℝ) (ν : Measure (RadialHistory T)) {h : ℕ}
    (τ : Fin h → ℝ) (target : Measure ℝ≥0) extends CubicHopSamples Ω E d κ ρ h where
  radial : Ω → RadialHistory T
  measurable_radial : Measurable radial
  radial_marginal : law.map radial = neutralRadialLaw ν
  marked_radius : ∀ i ω, (sample i ω).1 = (radial ω).val (τ i)
  separation : Ω × ℝ → Spatial
  measurable_separation : Measurable separation
  measurable_total : Measurable (fun ω => (halfEnergy (fun v => ∑ i, current i v) ω +
    physicalGauss d radial separation ω).toNNReal)
  observed_cost : law.map (fun ω => (halfEnergy (fun v => ∑ i, current i v) ω +
    physicalGauss d radial separation ω).toNNReal) = target

def PhysicalCubicHopPreparation.toSlab {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {d κ T : ℝ} {ρ : ℝ → ℝ} {ν : Measure (RadialHistory T)} [IsFiniteMeasure ν]
    {h : ℕ} {τ : Fin h → ℝ} {target : Measure ℝ≥0} (hT : 0 ≤ T) (hd : 0 < d)
    (p : PhysicalCubicHopPreparation Ω E d κ T ρ ν τ target) :
    CubicHopPreparation Ω E d κ ρ (physicalGaussBudget d ν 11) h target := by
  obtain ⟨nn,intG,bd⟩ := physical_gauss_moments hT hd ν p.law p.radial p.measurable_radial
    p.radial_marginal p.separation p.measurable_separation 11
  exact { toCubicHopSamples := p.toCubicHopSamples
          gauss := physicalGauss d p.radial p.separation
          gauss_nonneg := nn
          gauss_integrable := intG
          gauss_bound := bd
          cost := fun ω => (halfEnergy (fun v => ∑ i, p.current i v) ω +
            physicalGauss d p.radial p.separation ω).toNNReal
          measurable_cost := p.measurable_total
          energy := fun ω => Real.coe_toNNReal _ (add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (nn ω))
          cost_law := p.observed_cost }

/-- The manuscript's finite-duration amplitude on the fixed-hopping chart,
conditional on the source preparation and the Hamiltonian's equality with
its positive ordered Feynman–Kac series. Its Taylor polynomial uses the
right derivatives of the Hamiltonian amplitude itself. -/
theorem physical_cubic_slab_charge {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {d κ g T M Mₛ ρ₀ B : ℝ} (hd : 0 < d) (hk : 0 < κ) (chart : 0 < |g| ∧ |g| < M) (hT : 0 < T)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hn : ∀ r, 0 < r → 0 ≤ ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] (hB : 0 ≤ B)
    (bounded : ∀ r, 0 < r → |ρ r| ≤ B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν]
    (K : ∀ n, TimeCostKernel (2*n+1)) [∀ n, IsMarkovKernel (K n)]
    (source : ∀ n, ∀ᵐ τ ∂hopTimes T (2*n+1), Nonempty
      (PhysicalCubicHopPreparation Ω E d κ T ρ ν τ (K n τ)))
    (F : ℝ → ℝ) (transfer : EqOn F (fun u => slabAmplitude g T (T*(M+Mₛ)) u K) (Ici 0)) :
    let P := fun u : ℝ => ∑ k ∈ Finset.range 10, iteratedDerivWithin k F (Ici 0) 0 * u^k / (k.factorial:ℝ)
    let z := |g| * T
    let mass := exp (-(T*(M+Mₛ)))*sinh z
    let c := exp (-(T*(M+Mₛ)))*chordConstant κ ρ₀*z*cosh z/(Nat.factorial 9:ℝ)
    F 0 = mass ∧ (∀ u, 0 ≤ u → 0 ≤ F u ∧ F u ≤ mass) ∧
      Tendsto (fun u : ℝ => (F u-P u)/(u^10*log (1/u))) (𝓝[>] 0) (𝓝 c) ∧
      (0 < ρ₀ → (fun u => F u-P u) ~[𝓝[>] 0] fun u => c*(u^10*log (1/u))) := by
  intro P z mass c
  let H := fun u => slabAmplitude g T (T*(M+Mₛ)) u K
  have same (k : ℕ) : iteratedDerivWithin k F (Ici 0) 0 = iteratedDerivWithin k H (Ici 0) 0 :=
    iteratedDerivWithin_congr transfer Set.left_mem_Ici
  obtain ⟨zero,bd,L,asym⟩ := cubic_slab_charge hd hk (abs_pos.mp chart.1) hT hρ hn hB bounded tip
    (physicalGaussBudget d ν 11) (T*(M+Mₛ)) K (fun n => (source n).mono fun _ h =>
      h.elim fun p => ⟨p.toSlab hT.le hd⟩)
  have pol (u : ℝ) : P u = ∑ k ∈ Finset.range 10, iteratedDerivWithin k H (Ici 0) 0 * u^k / (k.factorial:ℝ) := by
    dsimp [P]
    simp_rw [same]
  have ev : F =ᶠ[𝓝[>] 0] H := by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with u hu
    exact transfer (show u ∈ Ici 0 from (show 0 < u from hu).le)
  refine ⟨(transfer Set.left_mem_Ici).trans zero, fun u hu => (transfer hu).symm ▸ bd u hu,?_,?_⟩
  · apply L.congr'
    filter_upwards [ev] with u he
    rw [he,pol]
  · intro hp
    apply (asym hp).congr_left ?_
    filter_upwards [ev] with u he
    rw [he,pol]

end UV.SeamResummed
