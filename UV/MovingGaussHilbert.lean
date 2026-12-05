import UV.MovingGaussQuotient

/-! The moving charge phase on the physical transverse Hilbert space and
the closure of the two normal kinetic derivatives under this unitary. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MovingGauss

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem phase_memLp {c : X → ℝ} (hc : Measurable c) (f : Lp ℂ 2 μ) :
    MemLp (fun x => phase (c x) * f x) 2 μ := by
  refine (Lp.memLp f).mono ?_ (.of_forall fun _ => by simp)
  exact ((show Continuous phase by unfold phase; fun_prop).measurable.comp hc).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)

private def phaseValue {c : X → ℝ} (hc : Measurable c) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (phase_memLp hc f).toLp _

private theorem phaseValue_ae {c : X → ℝ} (hc : Measurable c) (f : Lp ℂ 2 μ) :
    ⇑(phaseValue hc f) =ᵐ[μ] fun x => phase (c x)*f x := (phase_memLp hc f).coeFn_toLp

private def phaseIsometry {c : X → ℝ} (hc : Measurable c) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := phaseValue hc
  map_add' f g := by
    apply Lp.ext
    filter_upwards [phaseValue_ae hc (f+g), Lp.coeFn_add f g, Lp.coeFn_add (phaseValue hc f) (phaseValue hc g),
      phaseValue_ae hc f,phaseValue_ae hc g] with x h1 h2 h3 h4 h5
    rw [h1,h2,h3,Pi.add_apply,Pi.add_apply,h4,h5,mul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [phaseValue_ae hc (z • f), Lp.coeFn_smul z f, Lp.coeFn_smul z (phaseValue hc f),
      phaseValue_ae hc f] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h2,h3,Pi.smul_apply,Pi.smul_apply,h4]
    simp [mul_left_comm]
  norm_map' f := by
    change ‖(phase_memLp hc f).toLp _‖ = _
    rw [Lp.norm_toLp,Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (.of_forall fun x => by simp)

def phaseUnitary {c : X → ℝ} (hc : Measurable c) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (phaseIsometry hc) (by
    intro g
    refine ⟨phaseValue hc.neg g,Lp.ext ?_⟩
    filter_upwards [phaseValue_ae hc (phaseValue hc.neg g), phaseValue_ae hc.neg g] with x h1 h2
    change phaseValue hc (phaseValue hc.neg g) x = g x
    rw [h1,h2,←mul_assoc,mul_comm (phase (c x)),phase_cancel,one_mul])

theorem phaseUnitary_ae {c : X → ℝ} (hc : Measurable c) (f : Lp ℂ 2 μ) :
    ⇑(phaseUnitary hc f) =ᵐ[μ] fun x => phase (c x)*f x := phaseValue_ae hc f

/-- The radial and angular chart curves need only their physical base point.
The parameter is proper chart displacement and is independent for each
direction. -/
structure NormalChart (X : Type*) where
  curve : Fin 2 → X → ℝ → X
  at_zero : ∀ i x, curve i x 0 = x

def chartD (A : NormalChart X) (i : Fin 2) (f : X → ℂ) (x : X) : ℂ :=
  deriv (fun t => f (A.curve i x t)) 0

def chartCovD (A : NormalChart X) (i : Fin 2) (c : X → ℝ) (f : X → ℂ) (x : X) : ℂ :=
  chartD A i f x - ((deriv (fun t => c (A.curve i x t)) 0 : ℝ) : ℂ)*Complex.I*f x

omit [MeasurableSpace X] in
theorem chart_intertwine (A : NormalChart X) (c : X → ℝ) (f : X → ℂ)
    (hc : ∀ i x, DifferentiableAt ℝ (fun t => c (A.curve i x t)) 0)
    (hf : ∀ i x, DifferentiableAt ℝ (fun t => f (A.curve i x t)) 0) (i : Fin 2) (x : X) :
    chartCovD A i c (fun x => phase (c x)*f x) x = phase (c x)*chartD A i f x := by
  simpa only [chartCovD,chartD,A.at_zero] using
    moving_normal_covariant_derivative (hc i x).hasDerivAt (hf i x).hasDerivAt

abbrev NormalSlots (X : Type*) [MeasurableSpace X] (μ : Measure X) :=
  Lp ℂ 2 μ × (Fin 2 → Lp ℂ 2 μ)

def chartUnitary {c : X → ℝ} (hc : Measurable c) : NormalSlots X μ ≃ₜ NormalSlots X μ :=
  (phaseUnitary hc).toHomeomorph.prodCongr (Homeomorph.piCongrRight (fun _ => (phaseUnitary hc).toHomeomorph))

/-- Sobolev graph of a core. Both measured normal derivative components are
present in the same graph. The metric weights may depend on the chart point. -/
def coreGraph (A : NormalChart X) (core : Set (X → ℂ)) (w : Fin 2 → X → ℝ) (c : X → ℝ) :
    Set (NormalSlots X μ) :=
  {z | ∃ f ∈ core, (⇑z.1 =ᵐ[μ] f) ∧ ∀ i, ⇑(z.2 i) =ᵐ[μ] fun x => (w i x:ℂ)*chartCovD A i c f x}

/-- The graph closure defining the Friedrichs normal kinetic form transforms
unitarily. Both weighted derivatives are derived on the original core. -/
theorem normal_form_closure (A : NormalChart X) (core : Set (X → ℂ)) (w : Fin 2 → X → ℝ)
    {c : X → ℝ} (hm : Measurable c)
    (hc : ∀ i x, DifferentiableAt ℝ (fun t => c (A.curve i x t)) 0)
    (hf : ∀ f ∈ core, ∀ i x, DifferentiableAt ℝ (fun t => f (A.curve i x t)) 0) :
    (chartUnitary (μ:=μ) hm) '' closure (coreGraph A core w (fun _ => 0)) =
      closure (coreGraph A ((fun f x => phase (c x)*f x) '' core) w c) := by
  rw [Homeomorph.image_closure]
  congr 1
  ext z
  obtain ⟨v,rfl⟩ := (chartUnitary (μ:=μ) hm).surjective z
  have hpre (B : Set (NormalSlots X μ)) : chartUnitary hm v ∈ chartUnitary hm '' B ↔ v ∈ B := by
    constructor
    · rintro ⟨v',hv',hv⟩
      exact (chartUnitary hm).injective hv ▸ hv'
    · exact fun hv => ⟨v,hv,rfl⟩
  rw [hpre]
  have h0 (f : X → ℂ) (i x) : chartCovD A i (fun _ => 0) f x = chartD A i f x := by
    simp [chartCovD]
  have hz : ⇑((chartUnitary hm v).1) =ᵐ[μ] fun x => phase (c x)*v.1 x := phaseUnitary_ae hm v.1
  have hi (i : Fin 2) : ⇑((chartUnitary hm v).2 i) =ᵐ[μ] fun x => phase (c x)*(v.2 i x) := phaseUnitary_ae hm (v.2 i)
  constructor
  · rintro ⟨f,hf₀,hv,hD⟩
    refine ⟨_,⟨f,hf₀,rfl⟩,hz.trans ((Filter.EventuallyEq.rfl).mul hv),fun i => ?_⟩
    filter_upwards [hi i,hD i] with x hx hx'
    rw [hx,hx',h0,chart_intertwine _ _ _ hc (hf f hf₀)]
    ring
  · rintro ⟨_,⟨f,hf₀,rfl⟩,hv,hD⟩
    refine ⟨f,hf₀,?_,fun i => ?_⟩
    · filter_upwards [hz,hv] with x hx h
      exact mul_left_cancel₀ (by simp [phase] : phase (c x) ≠ 0) (hx.symm.trans h)
    · filter_upwards [hi i,hD i] with x hx h
      rw [hx,chart_intertwine _ _ _ hc (hf f hf₀)] at h
      rw [h0]
      exact mul_left_cancel₀ (by simp [phase] : phase (c x) ≠ 0) (h.trans (by ring))

end UV.MovingGauss
