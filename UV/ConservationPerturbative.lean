import UV.ConservationFibre
import UV.ConservationChannels

/-! Physical forward identity with the entire interference sum at the same multidegree. Real couplings have the same complex conjugation on every physical intermediate fibre. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



variable {M : Type*} [AddCommMonoid M] [DecidableEq M] [Finset.HasAntidiagonal M]
    [SigmaFinite μ] {diamond : Plane E} {T : M → Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ}


variable {N : Type*} {X : N → Type*} [∀ n, MeasurableSpace (X n)]

omit [CompleteSpace F] in
theorem Plane.perturbative_optical (α : M) (hc : ∀ β, diamond.Conserves (T β))
    (hi : diamond.IsometricAt T α) (v : F)
    (phase : K → Plane E → (n : N) → Measure (X n))
    (U : (k : K) → F ≃ₗᵢ[ℂ] Lp ℂ 2 (diamond.physicalIntermediateMeasure (phase k))) :
    ∀ᵐ k ∂μ, let a := fun β => diamond.totalRow (T β) v k
      let P := fun y => interference α (fun β => U k (a β) y)
      (∀ n, Integrable (fun x => P (Sigma.mk n x)) (phase k diamond n)) ∧
      HasSum (fun n => ∫ x, P (Sigma.mk n x) ∂phase k diamond n)
        (2*(inner ℂ v (a α)).im) := by
  filter_upwards [Plane.coefficient_row α hc hi v] with k he
  let a := fun β => diamond.totalRow (T β) v k
  obtain ⟨hg,eq⟩ := interference_resolution (U k) a α
  obtain ⟨hi,hs⟩ := Plane.channel_integral _ hg
  exact ⟨hi, (eq.trans he.symm) ▸ hs⟩

omit [CompleteSpace F] in
theorem Plane.coupling_convolution {ι : Type*} [DecidableEq ι]
    {A : (ι →₀ ℕ) → Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ}
    (α : ι →₀ ℕ) (hc : ∀ β, diamond.Conserves (A β))
    (hi : diamond.IsometricAt A α) (v : F)
    (phase : K → Plane E → (n : N) → Measure (X n))
    (U : (k : K) → F ≃ₗᵢ[ℂ] Lp ℂ 2 (diamond.physicalIntermediateMeasure (phase k))) :
    ∀ᵐ k ∂μ, let a := fun β => diamond.totalRow (A β) v k
      let f := fun β => U k (a β)
      HasSum (fun n => ∫ x, ∑ p ∈ Finset.antidiagonal α,
        (conj (f p.1 (Sigma.mk n x))*f p.2 (Sigma.mk n x)).re ∂phase k diamond n)
        (2*(inner ℂ v (a α)).im) := by
  filter_upwards [Plane.perturbative_optical α hc hi v phase U] with _ h
  exact h.2

end UV.SectorPlane
