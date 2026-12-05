import UV.ConstitutiveGaussReduction

/-! Singular-support transitions with shared spectator coordinates. The edge
measure need not have a density on the product of the incoming and outgoing
configuration spaces. The reverse term is the adjoint of the forward pairing
with respect to the very same transition measure. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace UV.MovingGauss

variable {X Z M B : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace M] [MeasurableSpace B]
    {μ : Measure X} {η : Measure Z}

structure HopIncidence (η : Measure Z) (μ : Measure X) where
  src : Z → X
  dest : Z → X
  src_ae : Measure.QuasiMeasurePreserving src η μ
  dest_ae : Measure.QuasiMeasurePreserving dest η μ

def forwardPair (H : HopIncidence η μ) (K : Z → ℂ) (f g : Lp ℂ 2 μ) (z : Z) : ℂ :=
  conj (f (H.dest z)) * (K z * g (H.src z))

def dressedAmplitude (H : HopIncidence η μ) (c : X → ℝ) (K : Z → ℂ) (z : Z) :=
  phase (c (H.dest z))*K z*phase (-c (H.src z))

theorem forward_pair_transport (H : HopIncidence η μ) {c : X → ℝ} (hc : Measurable c) (K : Z → ℂ)
    (f g : Lp ℂ 2 μ) :
    forwardPair H (dressedAmplitude H c K) (phaseUnitary hc f) (phaseUnitary hc g) =ᵐ[η] forwardPair H K f g := by
  filter_upwards [H.dest_ae.ae (phaseUnitary_ae hc f),H.src_ae.ae (phaseUnitary_ae hc g)] with z hf hg
  unfold forwardPair dressedAmplitude
  change phaseUnitary hc f (H.dest z) = _ at hf
  change phaseUnitary hc g (H.src z) = _ at hg
  rw [hf,hg]
  apply dressed_endpoint_matrix

def edgeForm (H : HopIncidence η μ) (K : Z → ℂ) (f g : Lp ℂ 2 μ) :=
  (∫ z, forwardPair H K f g z ∂η) + conj (∫ z, forwardPair H K g f z ∂η)

theorem edge_form_transport (H : HopIncidence η μ) {c : X → ℝ} (hc : Measurable c) (K : Z → ℂ) (f g : Lp ℂ 2 μ) :
    edgeForm H (dressedAmplitude H c K) (phaseUnitary hc f) (phaseUnitary hc g) = edgeForm H K f g := by
  unfold edgeForm
  rw [integral_congr_ae (forward_pair_transport H hc K f g), integral_congr_ae (forward_pair_transport H hc K g f)]

def edgeDomain (H : HopIncidence η μ) (K : Z → ℂ) (V : X → ℝ) (f g : Lp ℂ 2 μ) : Prop :=
  pairDomain (completeHop (fun _ _ => 0)) V f g ∧ Integrable (forwardPair H K f g) η ∧ Integrable (forwardPair H K g f) η

theorem edge_domain_transport (H : HopIncidence η μ) {c : X → ℝ} (hc : Measurable c) (K : Z → ℂ)
    (V : X → ℝ) (f g : Lp ℂ 2 μ) :
    edgeDomain H (dressedAmplitude H c K) V (phaseUnitary hc f) (phaseUnitary hc g) ↔ edgeDomain H K V f g := by
  have zero : dressedKernel c c (completeHop (fun _ _ => (0:ℂ))) = completeHop (fun _ _ => 0) := by
    funext x y
    simp [dressedKernel, completeHop]
  have hh := pair_domain_dressed hc (completeHop (fun _ _ => 0)) V f g
  rw [zero] at hh
  simp only [edgeDomain,hh,integrable_congr (forward_pair_transport H hc K f g),
    integrable_congr (forward_pair_transport H hc K g f)]

variable {μ₀ : Measure M} {ν : Measure B} [SFinite ν]

/-- The weak graph tested on the closed Friedrichs and transverse photon
form domains, with an independently measured full creation block plus its
adjoint. The specified onsite and Coulomb multiplication belong to V. -/
def transitionGraph (G : Set (NormalSlots (M × B) (μ₀.prod ν)))
    (S : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν)) (H : HopIncidence η (μ₀.prod ν)) (K : Z → ℂ) (V : M×B → ℝ) :
    Set (Lp ℂ 2 (μ₀.prod ν) × Lp ℂ 2 (μ₀.prod ν)) :=
  {p | ∃ g : ElectromagneticSlots μ₀ ν, g.1 ∈ G ∧ photonFiberGraph S g.1.1 g.2 ∧ g.1.1 = p.1 ∧
    edgeDomain H K V g.1.1 g.1.1 ∧ ∀ f : ElectromagneticSlots μ₀ ν, f.1 ∈ G → photonFiberGraph S f.1.1 f.2 →
      edgeDomain H K V f.1.1 f.1.1 → edgeDomain H K V f.1.1 g.1.1 ∧
      electromagneticForm (fun _ _ => 0) V f g + edgeForm H K f.1.1 g.1.1 = ⟪f.1.1,p.2⟫_ℂ}

theorem transition_graph_conjugate (G : Set (NormalSlots (M × B) (μ₀.prod ν)))
    (S : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν)) (H : HopIncidence η (μ₀.prod ν)) (K : Z → ℂ) (V : M×B → ℝ)
    {c : M → ℝ} (hc : Measurable c) (u v : Lp ℂ 2 (μ₀.prod ν)) :
    let h := hc.comp (measurable_fst (β:=B))
    (phaseUnitary h u,phaseUnitary h v) ∈ transitionGraph (chartUnitary h '' G) S H
        (dressedAmplitude H (c ∘ Prod.fst) K) V ↔ (u,v) ∈ transitionGraph G S H K V := by
  intro h
  let U := phaseUnitary (μ:=μ₀.prod ν) h
  let T := chartUnitary (μ:=μ₀.prod ν) h
  let W : ElectromagneticSlots μ₀ ν ≃ ElectromagneticSlots μ₀ ν := T.toEquiv.prodCongr U.toEquiv
  let K' := dressedAmplitude H (c ∘ Prod.fst) K
  have dom (f g : ElectromagneticSlots μ₀ ν) : edgeDomain H K' V (W f).1.1 (W g).1.1 ↔
      edgeDomain H K V f.1.1 g.1.1 := edge_domain_transport H h K V _ _
  have form (f g : ElectromagneticSlots μ₀ ν) : electromagneticForm (fun _ _ => 0) V (W f) (W g) +
      edgeForm H K' (W f).1.1 (W g).1.1 = electromagneticForm (fun _ _ => 0) V f g + edgeForm H K f.1.1 g.1.1 := by
    apply congrArg₂ (·+·) _ (edge_form_transport H h K _ _)
    apply congrArg₂ (·+·) _ (U.inner_map_map _ _)
    have h₀ : dressedKernel (c ∘ Prod.fst) (c ∘ Prod.fst) (fun _ _ => 0) = fun _ _ : M×B => 0 := by
      funext x y
      simp [dressedKernel]
    simpa only [h₀] using optical_form_conjugate h (fun _ _ => 0) V f.1 g.1
  have norm (f : ElectromagneticSlots μ₀ ν) : (W f).1 ∈ T '' G ↔ f.1 ∈ G := by
    constructor
    · rintro ⟨g,hg,he⟩
      exact T.injective he ▸ hg
    · exact fun hf => ⟨_,hf,rfl⟩
  have ph (f : ElectromagneticSlots μ₀ ν) : photonFiberGraph S (W f).1.1 (W f).2 ↔ photonFiberGraph S f.1.1 f.2 :=
    photon_fiber_unchanged S hc _ _
  have inn (f : ElectromagneticSlots μ₀ ν) : ⟪(W f).1.1,U v⟫_ℂ = ⟪f.1.1,v⟫_ℂ := U.inner_map_map _ _
  constructor
  · rintro ⟨g',hg,hp,he,hd,hw⟩
    obtain ⟨g,rfl⟩ := W.surjective g'
    refine ⟨g,(norm g).mp hg,(ph g).mp hp,U.injective he,(dom g g).mp hd,?_⟩
    intro f hf hp hd
    obtain ⟨h₁,h₂⟩ := hw (W f) ((norm f).mpr hf) ((ph f).mpr hp) ((dom f f).mpr hd)
    exact ⟨(dom f g).mp h₁,(form f g).symm.trans (h₂.trans (inn f))⟩
  · rintro ⟨g,hg,hp,he,hd,hw⟩
    refine ⟨W g,(norm g).mpr hg,(ph g).mpr hp,congrArg U he,(dom g g).mpr hd,?_⟩
    intro f' hf hp hd
    obtain ⟨f,rfl⟩ := W.surjective f'
    obtain ⟨h₁,h₂⟩ := hw f ((norm f).mp hf) ((ph f).mp hp) ((dom f f).mp hd)
    exact ⟨(dom f g).mpr h₁,(form f g).trans (h₂.trans (inn f).symm)⟩

/-- Creating a particle and a hole appends their positions to the old sector.
All spectators are shared exactly. The source projection and target lift
send null sets to null preimages for the physical sector measures. -/
def pairCreationEdges {P : Type*} [MeasurableSpace P] (σ : Measure X) (τ : Measure P) [SFinite τ] :
    HopIncidence (σ.prod τ) (σ.map (Sum.inl : X → X ⊕ (X × P)) +
      (σ.prod τ).map (Sum.inr : X × P → X ⊕ (X × P))) where
  src z := Sum.inl z.1
  dest := Sum.inr
  src_ae := by
    have h : Measure.QuasiMeasurePreserving (Sum.inl : X → X ⊕ (X×P)) σ
        (σ.map Sum.inl + (σ.prod τ).map Sum.inr) :=
      ⟨measurable_inl,Measure.absolutelyContinuous_of_le (Measure.le_iff.mpr fun s _ => by simp [Measure.add_apply])⟩
    exact h.comp Measure.quasiMeasurePreserving_fst
  dest_ae := ⟨measurable_inr,Measure.absolutelyContinuous_of_le (Measure.le_iff.mpr fun s _ => by simp [Measure.add_apply])⟩

open UV.SectorPlane

/-- The creation block on the measured gradient, with *all* spectator charges
retained. The opposite sign belongs to the hole. The common undressed weight
can carry the nonscalar heat, spin and normal factors of this matrix entry. -/
theorem pair_creation_phase {δ : Fin 3 → ℝ} {d a : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    (ha : 0<a) (χ : boundedGauge) (e old field : ℝ) (x v : Spatial) (coef : ℂ) :
    phase (e * (field + ∫ t in (0:ℝ)..1, poissonChordGradient δ χ.val a x v t)) * coef =
      phase (old + e*poissonReadout δ χ.val (x+v) a - e*poissonReadout δ χ.val x a) *
        (phase (e*field)*coef) * phase (-old) := by
  obtain ⟨B,hB⟩ := χ.property
  rw [measured_wilson_gradient_endpoint hd hδ ha hB]
  simp only [sub_eq_add_neg,phase_add]
  calc
    _ = (phase (-old)*phase old) *
        ((phase (e*poissonReadout δ χ.val (x+v) a) * phase (e*field) *
          phase (-(e*poissonReadout δ χ.val x a)))*coef) := by rw [phase_cancel,one_mul]
    _ = _ := by ring

/-- The actual creation/annihilation edge representation of the moving
Abelian Gauss quotient. No density in duplicated spectators is imposed.
The two normal components are closed on their geometric core, the Coulomb
term uses every nonharmonic torus mode, and the existing transverse Maxwell
generator keeps its original (possibly unbounded) photon-fiber domain. -/
theorem constitutive_gauss_transition_reduction {Y C : Type*} [MeasurableSpace Y] [MeasurableSpace C]
    (O : Occupied C) {δ : Fin 3 → ℝ} {d : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    {a : Y → ℝ} (hm : Measurable a) (hpos : ∀ y,0<a y) (A : NormalChart Y)
    (ha : ∀ i y, DifferentiableAt ℝ (fun t => a (A.curve i y t)) 0) (e V : ℝ) (χ : boundedGauge)
    (m : Measure (Y×C)) (n : Measure B) [SFinite n]
    (S : Submodule ℂ (Lp ℂ 2 n × Lp ℂ 2 n)) (onsite : (Y×C)×B → ℝ)
    (H : HopIncidence η (m.prod n)) (K : Z → ℂ) (w : Fin 2 → (Y×C)×B → ℝ)
    (core : Set (((Y×C)×B) → ℂ))
    (hcore : ∀ f ∈ core, ∀ i x, DifferentiableAt ℝ (fun t => f ((chargedNormalChart A).curve i x t)) 0)
    (u v : Lp ℂ 2 (m.prod n)) :
    let c := O.orbitPhase δ a e χ
    let P := c ∘ Prod.fst (β:=B)
    let hP := (O.phase_measurable hd hδ hm hpos e χ).comp (measurable_fst (β:=B))
    let W := fun x : (Y×C)×B => onsite x + O.coulomb δ a e V x.1
    (phaseUnitary hP u,phaseUnitary hP v) ∈ transitionGraph
      (closure (coreGraph (chargedNormalChart A) ((fun f x => phase (P x)*f x) '' core) w P))
      S H (dressedAmplitude H P K) W ↔
    (u,v) ∈ transitionGraph (closure (coreGraph (chargedNormalChart A) core w (fun _ => 0))) S H K W := by
  intro c P hP W
  rw [←normal_form_closure (chargedNormalChart A) core w hP (O.phase_differentiable hd hδ hpos A ha e χ) hcore]
  exact transition_graph_conjugate _ _ _ _ _ (O.phase_measurable hd hδ hm hpos e χ) u v

end UV.MovingGauss
