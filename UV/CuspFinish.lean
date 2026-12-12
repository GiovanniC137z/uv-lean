import UV.CuspFinishCovariance
import UV.CuspFinishState

/-! The common fluctuating-depth corollary for the magnetic pair current.
The strict margin pays the trace cost at fixed volume and temperature.
The one selected basis field supplies the partition, the positive state,
and every photon law; no assumed measurable spectral input is needed. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory UV.SectorPlane
open scoped ComplexInnerProductSpace

/-- The coded energies really diagonalize the self-adjoint operator
realizing the Maxwell plus pair-current Hamiltonian on the free domain. -/
theorem realized_code {L κ m g : ℝ} {hL : 0<L} {hκ : 0<κ} {r : Depth} {c : SpectrumCode}
    (hm : 0<m) (hc : validSpectrum hL hκ m g r c) :
    ∃ (a : ℝ) (R : EndOp) (hR : Function.Injective R),
      let H := thermalShiftedInverse R hR a
      IsCompactOperator R ∧ magneticGraph hL hκ m g r H ∧
      ∃ b : HilbertBasis ℕ ℂ MatterOccupation, ∀ j,
        state (lattice hL) m c j=b j ∧ ∃ hj : b j∈H.domain, H ⟨_,hj⟩=(level c j:ℂ) • b j := by
  obtain ⟨a,R,hR,compact,graph⟩ := (magnetic_graph_and_code hL hκ hm g r).1
  obtain ⟨b,hb⟩ := hc.1
  refine ⟨a,R,hR,compact,graph,b,?_⟩
  intro j
  obtain ⟨hj,act⟩ := graph.2.2 (c j).1
  refine ⟨hb j,?_⟩
  rw [←hb j]
  exact ⟨hj,act.trans (hc.2 j)⟩

/-- A single depth law, with no reweighting by the chosen mode. The
connected covariance is averaged at each signed nonzero frequency.
Arbitrary frequency-independent subtractions disappear fibrewise. -/
def MixedMode {d : ℝ} (hd : 0<d) (m β : ℝ) (f : ℝ → SpectrumCode) (ν : Measure ℝ)
    (i : MaxwellMode) : Prop :=
  let ρ := fun r => modeSpectrum hd m β i (f r)
  AEMeasurable ρ ν ∧ WeightLaws (photonFrequency d i) (ν.bind ρ) ∧
  ∀ (n : ℤ), n≠0 → ∀ s : ℝ → ℝ,
    let G := fun r => modeCoefficient hd m β i (f r) (s r) n
    Integrable G ν ∧ (∫ r,G r ∂ν) = energyResolvent (ν.bind ρ) (((2*π/β)*(n:ℝ))^2)

theorem mixed_mode [MeasurableSpace MatterOccupation] [BorelSpace MatterOccupation]
    {L κ m β D g : ℝ} {hL : 0<L} {hκ : 0<κ}
    (hm : 0<m) (hβ : 0<β) (form : SharpComparison hL hκ m D)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (support : ∀ᵐ r ∂ν, r∈Depth)
    (f : ℝ → SpectrumCode) (hf : AEMeasurable f ν)
    (h : ∀ r : Depth, validSpectrum hL hκ m g r (f r)) (i : MaxwellMode) :
    MixedMode (lattice_pos hL) m β f ν i := by
  unfold MixedMode
  intro ρ
  have hd := lattice_pos hL
  have hρ : AEMeasurable ρ ν := (measurable_mode_spectrum hd m β i).comp_aemeasurable hf
  have laws : ∀ᵐ r ∂ν, WeightLaws (photonFrequency (lattice hL) i) (ρ r) :=
    support.mono (fun r hr => code_weight hm hβ form (h ⟨r,hr⟩) i)
  refine ⟨hρ,WeightLaws.bind (photonFrequency_pos hd i) ν ρ hρ laws,?_⟩
  intro n hn s G
  let x := ((2*π/β)*(n:ℝ))^2
  have hx : 0<x := sq_pos_of_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn))
  have eq : G =ᵐ[ν] fun r => energyResolvent (ρ r) x :=
    support.mono (fun r hr => code_connected hm hβ form (h ⟨r,hr⟩) i (s r) n hn)
  obtain ⟨integ,val⟩ := WeightLaws.resolvent_bind hx ν ρ hρ laws
  exact ⟨integ.congr eq.symm,(integral_congr_ae eq).trans val⟩

set_option maxHeartbeats 350000 in
/-- Corollary `cor:pairferm-cusp-uv`. At fixed positive mass, temperature
parameter, cube side and heat parameter, the coupling interval is open
and nontrivial. The trace is the sum over a complete occupation eigenbasis.
Every finite inverse power is integrable against the unnormalized law. -/
theorem pairferm_cusp_uv {L κ m β A : ℝ} (hL : 0<L) (hκ : 0<κ) (hm : 0<m)
    (hβ : 0<β) (hA : 0<A) {w : ℝ → ℝ} (hw : CuspDensity w A) :
    ∃ D : ℝ, 0<D ∧ SharpComparison hL hκ m D ∧ 0<sqrt (A/(β*D)) ∧
    ∀ g : ℝ, |g|<sqrt (A/(β*D)) → ∃ f : ℝ → SpectrumCode,
      let d := lattice hL
      let Z := fun r => codeTrace β (f r)
      let ν := weightedDepth w Z
      (∀ j, AEMeasurable (fun r => level (f r) j) depthVolume) ∧
      AEMeasurable Z depthVolume ∧
      (∀ r : Depth, validSpectrum hL hκ m g r (f r) ∧
        (∃ (a : ℝ) (R : EndOp) (hR : Function.Injective R),
          let H := thermalShiftedInverse R hR a
          IsCompactOperator R ∧ magneticGraph hL hκ m g r H ∧
          ∃ b : HilbertBasis ℕ ℂ MatterOccupation, ∀ j,
            state d m (f r) j=b j ∧ ∃ hj : b j∈H.domain, H ⟨_,hj⟩=(level (f r) j:ℂ) • b j) ∧
        Summable (fun j => exp (-β*level (f r) j)) ∧ Z r = ∑' j,exp (-β*level (f r) j) ∧
        0<Z r ∧ Z r ≤ freeTrace d m β*exp (β*(D*g^2/(r:ℝ)^3))) ∧
      (∀ n : ℕ, IntegrableOn (fun r => w r*Z r*r⁻¹^n) (Ioc 0 1)) ∧
      0 < (∫ r in Ioc 0 1, w r*Z r) ∧ IsProbabilityMeasure ν ∧ GibbsState d m β ν f ∧
      ∀ i : MaxwellMode, MixedMode (lattice_pos hL) m β f ν i := by
  obtain ⟨D,hD,form⟩ := magnetic_uniform_comparison hL hκ m
  refine ⟨D,hD,form,by positivity,?_⟩
  intro g hg
  letI : MeasurableSpace MatterOccupation := borel _
  letI : BorelSpace MatterOccupation := ⟨rfl⟩
  obtain ⟨f,hf,h⟩ := choose_spectrum hL hκ hm g
  refine ⟨f,?_⟩
  intro d Z ν
  have hZ : AEMeasurable Z depthVolume := (measurable_code_trace β).comp_aemeasurable hf
  have margin : β*D*g^2<A := by
    have hs := sq_lt_sq' (by linarith [abs_nonneg g] : -sqrt (A/(β*D)) < |g|) hg
    rw [sq_abs,sq_sqrt (by positivity)] at hs
    exact (mul_comm ..).trans_lt ((lt_div_iff₀ (mul_pos hβ hD)).mp hs)
  have hz (r : ℝ) (hr : r∈Ioc 0 1) : 0<Z r ∧ Z r≤freeTrace d m β*exp (β*D*g^2/r^3) := by
    obtain ⟨pos,bound⟩ := (code_trace hm hβ form (h ⟨r,hr⟩)).2.2
    refine ⟨pos,bound.trans_eq ?_⟩
    change freeTrace d m β*exp (β*(D*g^2/r^3))=_
    congr 2
    ring
  have z0 : 0≤freeTrace d m β := tsum_nonneg (fun _ => (exp_pos _).le)
  obtain ⟨moments,pos,prob⟩ := cusp_normalize margin (by positivity) z0 hw hZ hz
  letI : IsProbabilityMeasure ν := prob
  have ac : ν ≪ depthVolume := depth_dominated w Z
  have support : ∀ᵐ r ∂ν, r∈Depth := ac.ae_le (ae_restrict_mem measurableSet_Ioc)
  have hfν := hf.mono_ac ac
  have me (j : ℕ) : AEMeasurable (fun r => level (f r) j) depthVolume :=
    (show Measurable (fun c => level c j) from (measurable_pi_apply j).snd).comp_aemeasurable hf
  have mixed : GibbsState d m β ν f :=
    mixed_gibbs_state ν f hfν (support.mono (fun r hr => code_normalized hm hβ form (h ⟨r,hr⟩)))
  have modes := mixed_mode hm hβ form ν support f hfν h
  exact ⟨me,hZ,
    fun r => ⟨h r,realized_code hm (h r),code_trace hm hβ form (h r)⟩,moments,pos,prob,
    mixed,modes⟩

end UV.ThermalPair.Smeared.Interaction.Cube
