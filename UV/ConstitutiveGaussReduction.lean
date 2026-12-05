import UV.MovingGaussMaxwell
import UV.MovingGaussPoisson

/-! The moving optically measured Abelian Gauss quotient on the spatial torus.
The number, positions, spin slots and signs of occupied particles may vary
between sectors. Normal motion at fixed occupation changes only the readout;
the photon Hilbert coordinate is independent. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace UV.MovingGauss
open UV.SectorPlane

variable {Y C B : Type*} [MeasurableSpace Y] [MeasurableSpace C] [MeasurableSpace B]

/-- General measurable finite position sectors. The unused slots after the
occupation number do not enter a charge, a phase, or an energy. -/
structure Occupied (C : Type*) [MeasurableSpace C] where
  count : C → ℕ
  sign : ℕ → C → ℝ
  point : ℕ → C → Spatial
  count_meas : Measurable count
  sign_meas : ∀ i, Measurable (sign i)
  point_meas : ∀ i, Measurable (point i)

def Occupied.orbitPhase (O : Occupied C) (δ : Fin 3 → ℝ) (a : Y → ℝ) (e : ℝ) (χ : boundedGauge)
    (m : Y × C) : ℝ := e*∑ j ∈ Finset.range (O.count m.2),
      O.sign j m.2 * poissonReadout δ χ.val (O.point j m.2) (a m.1)

def Occupied.gaussGenerator (O : Occupied C) {δ : Fin 3 → ℝ} {d : ℝ}
    (hd : 0<d) (hδ : ∀ i,d≤δ i) {a : Y → ℝ} (hpos : ∀ y,0<a y) (e : ℝ) (m : Y × C) :
    boundedGauge →ₗ[ℝ] ℝ :=
  e • ∑ j ∈ Finset.range (O.count m.2), O.sign j m.2 • poissonEvaluation hd hδ (hpos m.1) (O.point j m.2)

omit [MeasurableSpace Y] in
theorem Occupied.gauss_solution (O : Occupied C) {δ : Fin 3 → ℝ} {d : ℝ}
    (hd : 0<d) (hδ : ∀ i,d≤δ i) {a : Y → ℝ} (hpos : ∀ y,0<a y) (e : ℝ) (m : Y × C)
    (Ψ : boundedGauge → ℂ) :
    Gauss (O.gaussGenerator hd hδ hpos e m) Ψ ↔ ∀ χ, Ψ χ = phase (O.orbitPhase δ a e χ m)*Ψ 0 := by
  rw [gauss_iff]
  simp [gaussGenerator, LinearMap.sum_apply, orbitPhase, poissonEvaluation]

theorem Occupied.phase_measurable (O : Occupied C) {δ : Fin 3 → ℝ} {d : ℝ}
    (hd : 0<d) (hδ : ∀ i,d≤δ i) {a : Y → ℝ} (ha : Measurable a) (hpos : ∀ y,0<a y)
    (e : ℝ) (χ : boundedGauge) : Measurable (O.orbitPhase δ a e χ) := by
  let f (j : ℕ) (m : Y × C) := O.sign j m.2 * poissonReadout δ χ.val (O.point j m.2) (a m.1)
  have h (j : ℕ) : Measurable (f j) :=
    ((O.sign_meas j).comp measurable_snd).mul (measurable_readout hd hδ χ
      ((O.point_meas j).comp measurable_snd) (ha.comp measurable_fst) (fun m => hpos m.1))
  have H : Measurable (fun t : ℕ × (Y × C) => e * ∑ j ∈ Finset.range t.1, f j t.2) :=
    measurable_from_prod_countable_right (fun n => (Finset.measurable_sum (Finset.range n) (fun j _ => h j)).const_mul e)
  exact H.comp (((O.count_meas.comp measurable_snd).prodMk measurable_id))

def chargedNormalChart (A : NormalChart Y) : NormalChart ((Y × C) × B) where
  curve i x t := ((A.curve i x.1.1 t,x.1.2),x.2)
  at_zero i x := by simp [A.at_zero]

omit [MeasurableSpace Y] [MeasurableSpace B] in
theorem Occupied.phase_differentiable (O : Occupied C) {δ : Fin 3 → ℝ} {d : ℝ}
    (hd : 0<d) (hδ : ∀ i,d≤δ i) {a : Y → ℝ} (hpos : ∀ y,0<a y) (A : NormalChart Y)
    (ha : ∀ i y, DifferentiableAt ℝ (fun t => a (A.curve i y t)) 0) (e : ℝ) (χ : boundedGauge)
    (i : Fin 2) (x : (Y × C) × B) :
    DifferentiableAt ℝ (fun t => O.orbitPhase δ a e χ ((chargedNormalChart A).curve i x t).1) 0 := by
  obtain ⟨M,hM⟩ := χ.property
  dsimp only [orbitPhase,chargedNormalChart]
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro j _
  apply DifferentiableAt.const_mul
  exact (poissonReadout_derivative hd hδ (hpos (A.curve i x.1.1 0)) hM (O.point j x.1.2)).differentiableAt.comp (f:=fun t => a (A.curve i x.1.1 t)) 0 (ha i x.1.1)

def Occupied.coulomb (O : Occupied C) (δ : Fin 3 → ℝ) (a : Y → ℝ) (e V : ℝ) (m : Y × C) : ℝ :=
  ∑' k : NonzeroMode, let p := orderedTorusMomentum δ k.val;
    e^2 * Real.exp (-(2*a m.1*‖p‖)) *
      ‖chargeMode (fun j : Fin (O.count m.2) => O.sign j m.2)
        (fun j : Fin (O.count m.2) => O.point j m.2) p‖^2 / ‖p‖^2 / (2*V)

omit [MeasurableSpace Y] in
theorem Occupied.coulomb_hasSum (O : Occupied C) {δ : Fin 3 → ℝ} {d : ℝ}
    (hd : 0<d) (hδ : ∀ i,d≤δ i) {a : Y → ℝ} (hpos : ∀ y,0<a y) (e V : ℝ) (m : Y × C) :
    HasSum (fun k : NonzeroMode => let p := orderedTorusMomentum δ k.val;
      e^2 * Real.exp (-(2*a m.1*‖p‖)) * ‖chargeMode (fun j : Fin (O.count m.2) => O.sign j m.2)
        (fun j : Fin (O.count m.2) => O.point j m.2) p‖^2 / ‖p‖^2 / (2*V)) (O.coulomb δ a e V m) :=
  (configuration_coulomb_summable hd hδ (hpos _) e V _ _).hasSum

/-- The graph of the full gauge Hamiltonian equals the dressed transverse graph.
Its normal slots are the original Friedrichs form closure, its photon slot
is the given transverse Maxwell form operator on its true domain, and
its potential includes the complete positive-width Coulomb energy. -/
theorem constitutive_gauss_reduction (O : Occupied C) {δ : Fin 3 → ℝ} {d : ℝ}
    (hd : 0<d) (hδ : ∀ i,d≤δ i) {a : Y → ℝ} (hm : Measurable a) (hpos : ∀ y,0<a y)
    (A : NormalChart Y) (ha : ∀ i y, DifferentiableAt ℝ (fun t => a (A.curve i y t)) 0)
    (e V : ℝ) (χ : boundedGauge) (μ : Measure (Y × C)) (ν : Measure B) [SFinite ν]
    (S : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν)) (onsite : (Y × C) × B → ℝ)
    (K : (Y × C) × B → (Y × C) × B → ℂ) (w : Fin 2 → (Y × C) × B → ℝ)
    (core : Set (((Y × C) × B) → ℂ))
    (hcore : ∀ f ∈ core, ∀ i x, DifferentiableAt ℝ (fun t => f ((chargedNormalChart A).curve i x t)) 0)
    (u v : Lp ℂ 2 (μ.prod ν)) :
    let c := O.orbitPhase δ a e χ
    let P := c ∘ Prod.fst (β:=B)
    let hP := (O.phase_measurable hd hδ hm hpos e χ).comp (measurable_fst (β:=B))
    let W := fun x : (Y × C) × B => onsite x + O.coulomb δ a e V x.1
    (phaseUnitary hP u,phaseUnitary hP v) ∈ electromagneticGraph
      (closure (coreGraph (chargedNormalChart A) ((fun f x => phase (P x)*f x) '' core) w P))
      S (dressedKernel P P K) W ↔
    (u,v) ∈ electromagneticGraph (closure (coreGraph (chargedNormalChart A) core w (fun _ => 0))) S K W := by
  intro c P hP W
  rw [←normal_form_closure (chargedNormalChart A) core w hP (O.phase_differentiable hd hδ hpos A ha e χ) hcore]
  exact electromagnetic_graph_conjugate _ _ _ _ (O.phase_measurable hd hδ hm hpos e χ) u v

end UV.MovingGauss
