import UV.MovingGaussModes

/-! Assembly of the Gauss reduction on the closed normal graph. An occupation
configuration may include spin labels and any number of particles and holes.
The complete hopping kernel contains its adjoint, while the multiplication
part includes the onsite energy and the finite torus Coulomb square. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace UV.MovingGauss

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def completeHop (K : X → X → ℂ) (x y : X) : ℂ := K x y + conj (K y x)

omit [MeasurableSpace X] in
theorem completeHop_dressed (c : X → ℝ) (K : X → X → ℂ) :
    completeHop (dressedKernel c c K) = dressedKernel c c (completeHop K) := by
  funext x y
  unfold completeHop
  rw [dressed_adjoint_kernel]
  unfold dressedKernel
  ring

def hopPair (K : X → X → ℂ) (f g : Lp ℂ 2 μ) : ℂ :=
  ∫ x, conj (f x) * (∫ y, K x y * g y ∂μ) ∂μ

def potentialPair (V : X → ℝ) (f g : Lp ℂ 2 μ) : ℂ :=
  ∫ x, conj (f x) * ((V x:ℂ) * g x) ∂μ

/-- The domain is the integrable domain of the actual absolute matrix-element
integrands. Haar and configuration measures can carry arbitrary weights. -/
def pairDomain (K : X → X → ℂ) (V : X → ℝ) (f g : Lp ℂ 2 μ) : Prop :=
  Integrable (fun x => conj (f x)*((V x:ℂ)*g x)) μ ∧
  Integrable (fun x => ‖f x‖ * ∫ y, ‖K x y * g y‖ ∂μ) μ ∧
  ∀ᵐ x ∂μ, Integrable (fun y => K x y * g y) μ

private theorem dressedAction_ae {c : X → ℝ} (hc : Measurable c) (K : X → X → ℂ)
    (g : Lp ℂ 2 μ) (x : X) :
    (fun y => dressedKernel c c K x y * (phaseUnitary hc g) y) =ᵐ[μ]
      (fun y => phase (c x) * (K x y * g y)) := by
  filter_upwards [phaseUnitary_ae hc g] with y hy
  rw [hy]
  unfold dressedKernel
  calc
    _ = (phase (-c y)*phase (c y)) * (phase (c x)*(K x y*g y)) := by ring
    _ = _ := by rw [phase_cancel,one_mul]

private theorem dressedPotential_ae {c : X → ℝ} (hc : Measurable c) (V : X → ℝ)
    (f g : Lp ℂ 2 μ) :
    (fun x => conj ((phaseUnitary hc f) x)*((V x:ℂ)*(phaseUnitary hc g) x)) =ᵐ[μ]
      fun x => conj (f x)*((V x:ℂ)*g x) := by
  filter_upwards [phaseUnitary_ae hc f,phaseUnitary_ae hc g] with x hf hg
  rw [hf,hg,map_mul]
  have hφ : conj (phase (c x))*phase (c x) = 1 := by
    rw [mul_comm, Complex.mul_conj, ←Complex.sq_norm, phase_norm]; norm_num
  calc
    _ = (conj (phase (c x))*phase (c x)) * (conj (f x)*((V x:ℂ)*g x)) := by ring
    _ = _ := by rw [hφ,one_mul]

theorem pair_domain_dressed {c : X → ℝ} (hc : Measurable c) (K : X → X → ℂ)
    (V : X → ℝ) (f g : Lp ℂ 2 μ) :
    pairDomain (dressedKernel c c K) V (phaseUnitary hc f) (phaseUnitary hc g) ↔
      pairDomain K V f g := by
  have he (x : X) :
      (fun y => ‖dressedKernel c c K x y * (phaseUnitary hc g) y‖) =ᵐ[μ] fun y => ‖K x y*g y‖ := by
    filter_upwards [dressedAction_ae hc K g x] with y h
    rw [h, norm_mul, phase_norm, one_mul]
  have hv : (fun x => ‖phaseUnitary hc f x‖ * ∫ y, ‖dressedKernel c c K x y * (phaseUnitary hc g) y‖ ∂μ)
      =ᵐ[μ] (fun x => ‖f x‖ * ∫ y, ‖K x y*g y‖ ∂μ) := by
    filter_upwards [phaseUnitary_ae hc f] with x h
    rw [h,norm_mul,phase_norm,one_mul, integral_congr_ae (he x)]
  have hi (x : X) : Integrable (fun y => dressedKernel c c K x y*(phaseUnitary hc g) y) μ ↔
        Integrable (fun y => K x y*g y) μ := by
    rw [integrable_congr (dressedAction_ae hc K g x)]
    exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by simp [phase] : phase (c x) ≠ (0:ℂ))) _
  simp only [pairDomain,integrable_congr (dressedPotential_ae hc V f g),integrable_congr hv,hi]

theorem hop_pair_dressed {c : X → ℝ} (hc : Measurable c) (K : X → X → ℂ) (f g : Lp ℂ 2 μ) :
    hopPair (dressedKernel c c K) (phaseUnitary hc f) (phaseUnitary hc g) = hopPair K f g := by
  apply integral_congr_ae
  filter_upwards [phaseUnitary_ae hc f] with x h
  rw [h, integral_congr_ae (dressedAction_ae hc K g x), integral_const_mul]
  have H := dressed_endpoint_matrix 0 (c x) (f x) (∫ y, K x y * g y ∂μ) 1
  simpa using H

def opticalForm (K : X → X → ℂ) (V : X → ℝ) (f g : NormalSlots X μ) : ℂ :=
  (∑ i, ⟪f.2 i, g.2 i⟫_ℂ) + potentialPair V f.1 g.1 + hopPair (completeHop K) f.1 g.1

theorem optical_form_conjugate {c : X → ℝ} (hc : Measurable c) (K : X → X → ℂ)
    (V : X → ℝ) (f g : NormalSlots X μ) :
    opticalForm (dressedKernel c c K) V (chartUnitary hc f) (chartUnitary hc g) =
      opticalForm K V f g := by
  unfold opticalForm
  rw [completeHop_dressed]
  change (∑ i, ⟪phaseUnitary hc (f.2 i), phaseUnitary hc (g.2 i)⟫_ℂ) +
      potentialPair V (phaseUnitary hc f.1) (phaseUnitary hc g.1) +
      hopPair _ (phaseUnitary hc f.1) (phaseUnitary hc g.1) = _
  simp only [LinearIsometryEquiv.inner_map_map,hop_pair_dressed]
  rw [show potentialPair V (phaseUnitary hc f.1) (phaseUnitary hc g.1) = potentialPair V f.1 g.1 from
    integral_congr_ae (dressedPotential_ae hc V f.1 g.1)]

/-- The weak operator is specified by testing the full sesquilinear form
against every configuration in the common closed kinetic and potential domain. -/
def representedGraph (G : Set (NormalSlots X μ)) (K : X → X → ℂ) (V : X → ℝ) :
    Set (Lp ℂ 2 μ × Lp ℂ 2 μ) :=
  {p | ∃ g ∈ G, g.1 = p.1 ∧ pairDomain (completeHop K) V g.1 g.1 ∧
    ∀ f ∈ G, pairDomain (completeHop K) V f.1 f.1 →
      pairDomain (completeHop K) V f.1 g.1 ∧ opticalForm K V f g = ⟪f.1,p.2⟫_ℂ}

theorem represented_graph_conjugate (G : Set (NormalSlots X μ)) (K : X → X → ℂ) (V : X → ℝ)
    {c : X → ℝ} (hc : Measurable c) (u v : Lp ℂ 2 μ) :
    (phaseUnitary hc u,phaseUnitary hc v) ∈ representedGraph (chartUnitary hc '' G) (dressedKernel c c K) V ↔
      (u,v) ∈ representedGraph G K V := by
  have dom (f g : NormalSlots X μ) :
      pairDomain (completeHop (dressedKernel c c K)) V (chartUnitary hc f).1 (chartUnitary hc g).1 ↔
        pairDomain (completeHop K) V f.1 g.1 := by
    rw [completeHop_dressed]
    exact pair_domain_dressed hc _ V f.1 g.1
  have hin (f : NormalSlots X μ) : ⟪(chartUnitary hc f).1,phaseUnitary hc v⟫_ℂ = ⟪f.1,v⟫_ℂ :=
    (phaseUnitary hc).inner_map_map _ _
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,he,hd,hw⟩
    refine ⟨g,hg,(phaseUnitary hc).injective he,(dom g g).mp hd,?_⟩
    intro f hf hdom
    obtain ⟨had,hom⟩ := hw _ ⟨f,hf,rfl⟩ ((dom f f).mpr hdom)
    exact ⟨(dom f g).mp had, by rwa [optical_form_conjugate,hin] at hom⟩
  · rintro ⟨g,hg,he,hd,hw⟩
    refine ⟨_,⟨g,hg,rfl⟩,congrArg (phaseUnitary hc) he,(dom g g).mpr hd,?_⟩
    rintro _ ⟨f,hf,rfl⟩ hdom
    obtain ⟨had,hom⟩ := hw f hf ((dom f f).mp hdom)
    exact ⟨(dom f g).mpr had,by rwa [optical_form_conjugate,hin]⟩

end UV.MovingGauss
