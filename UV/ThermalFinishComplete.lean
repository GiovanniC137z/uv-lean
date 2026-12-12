import UV.ThermalFinishConstant
import UV.ThermalFinishSegments
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Common-depth electric vacuum normalization and marked graphs.
One unexpanded determinant is used for the entire preparation. A
disconnected graph may solve one switching transfer in each component.
Its labelled loops and edges are indexed together at the same depth. -/
noncomputable section
open MeasureTheory
namespace UV.SectorPlane.Instantaneous

/-- One switch transfer was eliminated in Routed. With several components
the remaining solved transfers may depend jointly on all momentum variables. -/
structure ExtraSwitches (J V : Type*) (k a : ℕ) where
  ν : Switches k × Modes J V → Fin a → ℝ
  measurable : ∀ i, Measurable (fun z => ν z i)

variable {δ : Fin 3 → ℝ} {d κ m g c : ℝ} {hd : 0 < d} {hδ : ∀ i, d ≤ δ i}
    {J V X : Type*} {n k a M : ℕ} {N : V → ℕ}
    {kind : Fin n ⊕ J → OrderedPhotonKind}

def ExtraSwitches.weight (S : ExtraSwitches J V k a) (P : Profile) (z : Switches k × Modes J V) : ℂ :=
  ∏ i, (P.freq (S.ν z i):ℂ)

theorem ExtraSwitches.weight_meas (S : ExtraSwitches J V k a) (P : Profile) :
    Measurable (S.weight P) := Finset.measurable_prod _ fun i _ =>
  Complex.continuous_ofReal.measurable.comp (P.freq_meas.comp (S.measurable i))

theorem ExtraSwitches.weight_bound (S : ExtraSwitches J V k a) (P : Profile) (z : Switches k × Modes J V) :
    ‖S.weight P z‖ ≤ P.cost^a := by
  rw [weight,norm_prod]
  have h (i) : ‖(P.freq (S.ν z i):ℂ)‖ ≤ P.cost := by
    rw [Complex.norm_real,Real.norm_of_nonneg (P.freq_bounds _).1]
    exact (P.freq_bounds _).2
  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i)).trans_eq (by simp)

namespace ElectricLaw
variable [Fintype J] [Fintype V] (W : ElectricLaw hd hδ (density_pos hd hδ).le)
    (T : ℝ) (hκ : 0 < κ) (hg : |g| < m) (P : Profile)

def coefficient (D : Routed kind X m M N k) (S : ExtraSwitches J V k a)
    (p : (Depth × Sample) × Switches k × Modes J V) : ℂ :=
  S.weight P p.2 * W.term T hκ hg P D p

theorem components_summable [DecidableEq V] (μ : Measure Depth) [IsProbabilityMeasure μ] (hc : 0<c)
    (hmom : Integrable (fun r : Depth => Real.exp (c/(r:ℝ)^3)) μ)
    [Fintype X] (kind : Fin n ⊕ J → OrderedPhotonKind) (M a : ℕ) (alloc : V → ℕ)
    (count : (N : V → ℕ) → HoppingFourierPlacements alloc N → ℕ)
    (D : (N : V → ℕ) → (f : HoppingFourierPlacements alloc N) → Routed kind X m M N (count N f))
    (S : (N : V → ℕ) → (f : HoppingFourierPlacements alloc N) → ExtraSwitches J V (count N f) a) :
    let G := fun N f => W.coefficient T hκ hg P (D N f) (S N f)
    (∀ N f, Integrable (G N f) (W.law μ J V (count N f))) ∧
      Summable (fun N : V → ℕ => ∑ f, ∫ z, ‖G N f z‖ ∂W.law μ J V (count N f)) := by
  intro G
  obtain ⟨B,h⟩ := W.marked_cost T hκ hg P μ hc hmom V X kind M
  have hi (N f) :
      Integrable (G N f) (W.law μ J V (count N f)) ∧
      (∫ z, ‖G N f z‖ ∂W.law μ J V (count N f)) ≤ (P.cost^a * B) * ∏ v, (|g|/m)^(N v) := by
    let F := W.term T hκ hg P (D N f)
    let ν := W.law μ J V (count N f)
    obtain ⟨hi,hb⟩ := h (D N f)
    have hx : AEStronglyMeasurable (G N f) ν :=
      (((S N f).weight_meas P).comp measurable_snd).aestronglyMeasurable.mul hi.aestronglyMeasurable
    have hu (z) : ‖G N f z‖ ≤ P.cost^a * ‖F z‖ := by
      change ‖(S N f).weight P z.2 * F z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((S N f).weight_bound _ _) (norm_nonneg _)
    have hdom := hi.norm.const_mul (P.cost^a)
    have hG := hdom.mono' hx (ae_of_all _ hu)
    refine ⟨hG,(integral_mono hG.norm hdom hu).trans ?_⟩
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg P.cost_nonneg _)
  have hm := (abs_nonneg g).trans_lt hg
  refine ⟨fun N f => (hi N f).1,?_⟩
  apply hopping_fourier_allocations_summable alloc (div_nonneg (abs_nonneg g) hm.le)
    ((div_lt_one hm).mpr hg) (fun _ => 1) (fun _ => zero_le_one) (P.cost^a * B) _
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  intro N f
  simpa only [one_mul] using (hi N f).2

end ElectricLaw

/-- The common-depth corollary on a rectangular torus. For each
profile and depth law the very same Maxwell–Coulomb probability law
works at all real charges and for all finite families of routed words.
The quotient is formal and requires no summation of the electric series. -/
theorem common_depth_electric (hd : 0 < d) (hδ : ∀ i, d ≤ δ i)
    (T : ℝ) (hκ : 0 < κ) (hg : 2*|g| < m) (hc : 0<c)
    (μ : Measure Depth) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun r : Depth => Real.exp (c/(r:ℝ)^3)) μ) (P : Profile) :
    let hg' : |g| < m := by linarith [abs_nonneg g]
    ∃ W : ElectricLaw hd hδ (density_pos hd hδ).le,
      (∀ q : ℝ, Integrable (W.det T hκ hg' q P.time P.time_meas P.time_bound) (μ.prod W.ν) ∧
        (∫ u, W.det T hκ hg' q P.time P.time_meas P.time_bound u ∂μ.prod W.ν) =
          (W.normalization T hκ hg' P μ q:ℂ) ∧
        0 < W.normalization T hκ hg' P μ q) ∧
      (∀ Z : PowerSeries ℂ, PowerSeries.constantCoeff Z = (W.normalization T hκ hg' P μ 0:ℂ) →
        IsUnit Z) ∧
      ∀ {J V X : Type} [Fintype J] [Fintype V] [DecidableEq V] [Fintype X]
        {n : ℕ} (kind : Fin n ⊕ J → OrderedPhotonKind) (M a : ℕ) (alloc : V → ℕ)
        (count : (N : V → ℕ) → HoppingFourierPlacements alloc N → ℕ)
        (D : (N : V → ℕ) → (f : HoppingFourierPlacements alloc N) → Routed kind X m M N (count N f))
        (S : (N : V → ℕ) → (f : HoppingFourierPlacements alloc N) → ExtraSwitches J V (count N f) a),
        let G := fun N f => W.coefficient T hκ hg' P (D N f) (S N f)
        (∀ N f, Integrable (G N f) (W.law μ J V (count N f))) ∧
          Summable (fun N : V → ℕ => ∑ f, ∫ z, ‖G N f z‖ ∂W.law μ J V (count N f)) := by
  intro hg'
  obtain ⟨W,h⟩ := common_depth_vacuum hd hδ T hκ hg hc μ hmom P.time P.time_meas P.time_bound
  refine ⟨W,fun q => ⟨(h q 0).2.1,W.normalization_complex T hκ hg' P μ q,(h q 0).2.2⟩,?_,?_⟩
  · intro Z hZ
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hZ]
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (h 0 0).2.2.ne')
  · intro J V X _ _ _ _ n kind M a alloc count D S
    exact W.components_summable T hκ hg' P μ hc hmom kind M a alloc count D S

end UV.SectorPlane.Instantaneous
