import UV.MovingGaussHamiltonian

/-! The transverse Maxwell form acts in the independent photon coordinate.
Its operator can be unbounded. The phase depends on charge positions and
normal data only, so its action preserves the exact operator graph of each
photon fiber. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace UV.MovingGauss

variable {M B : Type*} [MeasurableSpace M] [MeasurableSpace B]
    {μ : Measure M} {ν : Measure B} [SFinite ν]

private def fiberMember (S : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν)) (f d : B → ℂ) : Prop :=
  ∃ u v : Lp ℂ 2 ν, (u,v) ∈ S ∧ ⇑u =ᵐ[ν] f ∧ ⇑v =ᵐ[ν] d

omit [SFinite ν] in
private theorem fiberMember_smul (S : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν)) (α : ℝ)
    {f g d h : B → ℂ} (hf : g =ᵐ[ν] fun x => phase α*f x) (hd : h =ᵐ[ν] fun x => phase α*d x)
    (H : fiberMember S f d) : fiberMember S g h := by
  obtain ⟨u,v,hs,hu,hv⟩ := H
  refine ⟨phase α • u,phase α • v, S.smul_mem (phase α) hs,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul (phase α) u,hu,hf] with x h₁ h₂ h₃
    rw [h₁,h₃,Pi.smul_apply,h₂,smul_eq_mul]
  · filter_upwards [Lp.coeFn_smul (phase α) v,hv,hd] with x h₁ h₂ h₃
    rw [h₁,h₃,Pi.smul_apply,h₂,smul_eq_mul]

def photonFiberGraph (S : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν))
    (f d : Lp ℂ 2 (μ.prod ν)) : Prop :=
  ∀ᵐ m ∂μ, fiberMember S (fun x => f (m,x)) (fun x => d (m,x))

theorem photon_fiber_unchanged (S : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν)) {c : M → ℝ}
    (hc : Measurable c) (f d : Lp ℂ 2 (μ.prod ν)) :
    photonFiberGraph S (phaseUnitary (hc.comp measurable_fst) f) (phaseUnitary (hc.comp measurable_fst) d) ↔
      photonFiberGraph S f d := by
  let U := phaseUnitary (μ:=μ.prod ν) (hc.comp measurable_fst)
  have H (u : Lp ℂ 2 (μ.prod ν)) : ∀ᵐ m ∂μ, (fun x => U u (m,x)) =ᵐ[ν] fun x => phase (c m)*u (m,x) :=
    Measure.ae_ae_of_ae_prod (phaseUnitary_ae (hc.comp measurable_fst) u)
  have inv {g h : B → ℂ} {a : ℝ} (he : g =ᵐ[ν] fun x => phase a*h x) :
      h =ᵐ[ν] fun x => phase (-a)*g x := by
    filter_upwards [he] with x hx
    rw [hx, ←mul_assoc, phase_cancel, one_mul]
  constructor
  · intro h
    filter_upwards [h,H f,H d] with m hm hf hd
    exact fiberMember_smul S (-(c m)) (inv hf) (inv hd) hm
  · intro h
    filter_upwards [h,H f,H d] with m hm hf hd
    exact fiberMember_smul S (c m) hf hd hm

abbrev ElectromagneticSlots (μ : Measure M) (ν : Measure B) :=
  NormalSlots (M × B) (μ.prod ν) × Lp ℂ 2 (μ.prod ν)

/-- In the full Hamiltonian the photon kinetic term is the form of the supplied
transverse Maxwell operator on its own photon coordinate. The other derivative
slots are precisely the two normal kinetic coordinates. -/
def electromagneticForm (K : M × B → M × B → ℂ) (V : M × B → ℝ) (f g : ElectromagneticSlots μ ν) : ℂ :=
  opticalForm K V f.1 g.1 + ⟪f.2,g.2⟫_ℂ

def electromagneticGraph (G : Set (NormalSlots (M × B) (μ.prod ν)))
    (S : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν)) (K : M × B → M × B → ℂ) (V : M × B → ℝ) :
    Set (Lp ℂ 2 (μ.prod ν) × Lp ℂ 2 (μ.prod ν)) :=
  {p | ∃ g : ElectromagneticSlots μ ν, g.1 ∈ G ∧ photonFiberGraph S g.1.1 g.2 ∧
    g.1.1 = p.1 ∧ pairDomain (completeHop K) V g.1.1 g.1.1 ∧
    ∀ f : ElectromagneticSlots μ ν, f.1 ∈ G → photonFiberGraph S f.1.1 f.2 →
      pairDomain (completeHop K) V f.1.1 f.1.1 →
      pairDomain (completeHop K) V f.1.1 g.1.1 ∧ electromagneticForm K V f g = ⟪f.1.1,p.2⟫_ℂ}

theorem electromagnetic_graph_conjugate (G : Set (NormalSlots (M × B) (μ.prod ν)))
    (S : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν)) (K : M × B → M × B → ℂ) (V : M × B → ℝ)
    {c : M → ℝ} (hc : Measurable c) (u v : Lp ℂ 2 (μ.prod ν)) :
    let h := hc.comp (measurable_fst (β:=B))
    (phaseUnitary h u,phaseUnitary h v) ∈ electromagneticGraph (chartUnitary h '' G) S
        (dressedKernel (c ∘ Prod.fst) (c ∘ Prod.fst) K) V ↔ (u,v) ∈ electromagneticGraph G S K V := by
  intro h
  let U := phaseUnitary (μ:=μ.prod ν) h
  let T := chartUnitary (μ:=μ.prod ν) h
  let W : ElectromagneticSlots μ ν ≃ ElectromagneticSlots μ ν := T.toEquiv.prodCongr U.toEquiv
  let K' := dressedKernel (c ∘ Prod.fst) (c ∘ Prod.fst) K
  have dom (f g : ElectromagneticSlots μ ν) : pairDomain (completeHop K') V (W f).1.1 (W g).1.1 ↔
      pairDomain (completeHop K) V f.1.1 g.1.1 := by
    rw [show completeHop K' = _ from completeHop_dressed _ K]
    exact pair_domain_dressed h _ V f.1.1 g.1.1
  have form (f g : ElectromagneticSlots μ ν) : electromagneticForm K' V (W f) (W g) = electromagneticForm K V f g := by
    exact congrArg₂ (·+·) (optical_form_conjugate h K V f.1 g.1) (U.inner_map_map f.2 g.2)
  have norm (f : ElectromagneticSlots μ ν) : (W f).1 ∈ T '' G ↔ f.1 ∈ G := by
    constructor
    · rintro ⟨g,hg,he⟩
      exact T.injective he ▸ hg
    · intro hf
      exact ⟨_,hf,rfl⟩
  have ph (f : ElectromagneticSlots μ ν) : photonFiberGraph S (W f).1.1 (W f).2 ↔ photonFiberGraph S f.1.1 f.2 :=
    photon_fiber_unchanged S hc _ _
  have inn (f : ElectromagneticSlots μ ν) : ⟪(W f).1.1,U v⟫_ℂ = ⟪f.1.1,v⟫_ℂ := U.inner_map_map _ _
  constructor
  · rintro ⟨g',hg,hp,he,hd,hw⟩
    obtain ⟨g,rfl⟩ := W.surjective g'
    refine ⟨g,(norm g).mp hg,(ph g).mp hp,U.injective he,(dom g g).mp hd,?_⟩
    intro f hf hp hd
    obtain ⟨he₁,he₂⟩ := hw (W f) ((norm f).mpr hf) ((ph f).mpr hp) ((dom f f).mpr hd)
    exact ⟨(dom f g).mp he₁,(form f g).symm.trans (he₂.trans (inn f))⟩
  · rintro ⟨g,hg,hp,he,hd,hw⟩
    refine ⟨W g,(norm g).mpr hg,(ph g).mpr hp,congrArg U he,(dom g g).mpr hd,?_⟩
    intro f' hf hp hd
    obtain ⟨f,rfl⟩ := W.surjective f'
    obtain ⟨he₁,he₂⟩ := hw f ((norm f).mp hf) ((ph f).mp hp) ((dom f f).mp hd)
    exact ⟨(dom f g).mpr he₁,(form f g).trans (he₂.trans (inn f).symm)⟩

end UV.MovingGauss
