import UV.ConservationOrder
import UV.ConservationLocal

/-! Localization at a fixed multidegree of the real couplings. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



variable {M : Type*} [AddCommMonoid M] [DecidableEq M] [Finset.HasAntidiagonal M]
    [SigmaFinite μ] {diamond : Plane E} {T : M → Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ}


def Plane.IsometricAt (diamond : Plane E) (T : M → Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ)
    (α : M) : Prop :=
  ∀ f, ∑ p ∈ Finset.antidiagonal α,
    inner ℂ (outgoing f (fun β => T β diamond f) p.1) (outgoing f (fun β => T β diamond f) p.2) =
      if α=0 then (↑(‖f‖^2) : ℂ) else 0

omit [CompleteSpace F] in
theorem Plane.coefficient_row (α : M) (hc : ∀ β, diamond.Conserves (T β))
    (hi : diamond.IsometricAt T α) (v : F) :
    ∀ᵐ k ∂μ, let a := fun β => diamond.totalRow (T β) v k
      2*(inner ℂ v (a α)).im =
        ∑ p ∈ Finset.antidiagonal α, (inner ℂ (a p.1) (a p.2)).re := by
  let a := fun β => diamond.totalRow (T β) v
  let q := fun p : M × M => fun k => (inner ℂ (a p.1 k) (a p.2 k)).re
  have h (s : Set K) (hs : MeasurableSet s) (fs : μ s < ∞) :
      IntegrableOn (fun k => 2*(inner ℂ v (a α k)).im) s μ ∧
      IntegrableOn (fun k => ∑ p ∈ Finset.antidiagonal α, q p k) s μ ∧
      (∫ k in s, 2*(inner ℂ v (a α k)).im ∂μ)=
        ∫ k in s, ∑ p ∈ Finset.antidiagonal α, q p k ∂μ := by
    let f := indicatorConstLp 2 hs fs.ne v
    let w := fun β => T β diamond f
    have hw (β) : (w β : K → F) =ᵐ[μ] s.indicator (a β) := (hc β).row v s hs fs
    have hf : (f : K → F) =ᵐ[μ] s.indicator (fun _ => v) := indicatorConstLp_coeFn
    have hq (p : M × M) := local_interference s hs (w p.1) (w p.2) (hw _) (hw _)
    obtain ⟨hg,e⟩ := local_forward s hs f (w α) hf (hw _)
    have hm (p) (_ : p ∈ Finset.antidiagonal α) : Integrable (q p) (μ.restrict s) := (hq p).1
    refine ⟨hg,integrable_finset_sum _ hm,?_⟩
    rw [←e,coefficient_forward f w α (hi f),integral_finset_sum _ hm]
    exact Finset.sum_congr rfl (fun p _ => (hq p).2)
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs fs => (h s hs fs).1)
    (fun s hs fs => (h s hs fs).2.1) (fun s hs fs => (h s hs fs).2.2)

end UV.SectorPlane
