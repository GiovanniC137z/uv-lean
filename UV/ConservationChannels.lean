import UV.ConservationOrder

/-! Interference of two amplitudes in any complete physical resolution, including continuous channel phase spaces. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



variable {N : Type*} {X : N → Type*} [∀ n, MeasurableSpace (X n)]

theorem Plane.channel_integral {diamond : Plane E} {ν : Plane E → (n : N) → Measure (X n)}
    (g : (Σ n, X n) → ℝ) (hg : Integrable g (diamond.physicalIntermediateMeasure ν)) :
    (∀ n, Integrable (fun x => g (Sigma.mk n x)) (ν diamond n)) ∧
    HasSum (fun n => ∫ x, g (Sigma.mk n x) ∂ν diamond n)
      (∫ x, g x ∂diamond.physicalIntermediateMeasure ν) := by
  have h (n : N) : Integrable g (Measure.map (Sigma.mk n) (ν diamond n)) :=
    hg.mono_measure (Measure.le_sum (fun i => Measure.map (Sigma.mk i) (ν diamond i)) n)
  have m (n : N) : Measurable (Sigma.mk n : X n → Σ i, X i) :=
    measurable_iff_le_map.mpr (iInf_le (fun i =>
      (inferInstance : MeasurableSpace (X i)).map (Sigma.mk i)) n)
  refine ⟨fun n => (h n).comp_measurable (m n),?_⟩
  exact (hasSum_integral_measure hg).congr_fun fun n =>
    (integral_map (m n).aemeasurable (h n).aestronglyMeasurable).symm

variable {M : Type*} [AddCommMonoid M] [Finset.HasAntidiagonal M]

def interference (α : M) (f : M → ℂ) :=
  ∑ p ∈ Finset.antidiagonal α, (conj (f p.1) * f p.2).re

omit [CompleteSpace F] in
theorem interference_resolution {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (U : F ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (a : M → F) (α : M) :
    Integrable (fun y => interference α (fun β => U (a β) y)) ν ∧
    (∫ y, interference α (fun β => U (a β) y) ∂ν) =
      ∑ p ∈ Finset.antidiagonal α, (inner ℂ (a p.1) (a p.2)).re := by
  let f := fun p : M × M => fun y => (inner ℂ (U (a p.1) y) (U (a p.2) y)).re
  have hi (p) (_ : p ∈ Finset.antidiagonal α) : Integrable (f p) ν :=
    (L2.integrable_inner (𝕜:=ℂ) (U (a p.1)) (U (a p.2))).re
  have e : (fun y => interference α (fun β => U (a β) y)) =
      fun y => ∑ p ∈ Finset.antidiagonal α, f p y := by
    simp only [f,interference,RCLike.inner_apply']
  rw [e]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← U.inner_map_map,L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜:=ℂ) (U (a p.1)) (U (a p.2)))

end UV.SectorPlane
