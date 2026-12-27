import UV.HeatLinkMaxwellProbe
import UV.CompletionDiracMaxwellWick

/-! Ordered complex contractions on the same real product probability
as the determinant. The underlying variance is one half. The two
quadratures must therefore be formed with the prescribed square root. -/

noncomputable section
open MeasureTheory UV.NextCurvatureLaw UV.MarkedRoot.OrderedAction UV.ExpandedFredholm
open UV.ContinueCurvatureGaussian UV.FurtherCurvatureLine
namespace UV.HeatLinkMaxwell

open private scalar_half_variance_law from UV.AdvanceCurvatureWick
open private maxwellComplexPolynomial maxwell_complex_polynomial_eval from
  UV.CompletionDiracMaxwellWick

set_option maxHeartbeats 1200000

theorem half_coordinates {α : Type*} (S : Finset (ModeSlot 4)) (w : α → S → ℂ) (l : List α) :
    let F := fun i (ω : Sample) => ∑ j : S, w i j * (ω j : ℂ)
    let K := fun i j => ∑ k : S, w i k * ((1/2:ℝ):ℂ) * w j k
    Integrable (fun ω => (l.map fun i => F i ω).prod) (commonGaussian 4) ∧
      (∫ ω, (l.map fun i => F i ω).prod ∂commonGaussian 4) = pairingSum K l := by
  classical
  intro F K
  letI : IsProbabilityMeasure sourceGaussianBase := by
    rw [sourceGaussianBase_eq_gaussianReal]
    infer_instance
  have h := complex_poly_wick (fun _ : S => (1/2:ℝ)) (fun _ => by norm_num)
    (fun i j => maxwellComplexPolynomial (w i j)) l
  simp only [maxwell_complex_polynomial_eval,UV.MarkedPhoton.coordinateLaw,scalar_half_variance_law] at h
  have hp : MeasurePreserving S.restrict (commonGaussian 4)
      (Measure.pi (fun _ : S => sourceGaussianBase)) :=
    ⟨Finset.measurable_restrict S,
      Measure.infinitePi_map_restrict (fun _ : ModeSlot 4 => sourceGaussianBase)⟩
  exact ⟨hp.integrable_comp_of_integrable h.1, (integral_restrict_infinitePi
    (fun _ : ModeSlot 4 => sourceGaussianBase) h.1.aestronglyMeasurable).trans h.2⟩

theorem linear_word {α K : Type*} [Fintype α] [Fintype K]
    (slot : α → K → ModeSlot 4) (a : α → K → ℂ) (l : List α) :
    let F := fun i (ω : Sample) => ∑ k : K, a i k * (ω (slot i k) : ℂ)
    Integrable (fun ω => (l.map fun i => F i ω).prod) (commonGaussian 4) ∧
      (∫ ω, (l.map fun i => F i ω).prod ∂(commonGaussian 4)) =
        pairingSum (fun i j => ∫ ω, F i ω * F j ω ∂(commonGaussian 4)) l := by
  classical
  intro F
  let S := Finset.univ.image (fun q : α × K => slot q.1 q.2)
  let w (i : α) (j : S) : ℂ := ∑ k, if slot i k = j.val then a i k else 0
  have he (i : α) (ω : Sample) :
      (∑ j : S, w i j * (ω j : ℂ)) = F i ω := by
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    have hk : slot i k ∈ S :=
      Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩
    change (∑ j : S, (if slot i k = j.val then a i k else 0) * (ω j : ℂ)) = _
    let j₀ : S := ⟨slot i k, hk⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj
      have hh : slot i k ≠ j.val := fun e => hj (Subtype.ext e.symm)
      simp [hh]
    · simp
  have hw (xs : List α) :
      Integrable (fun ω => (xs.map fun i => F i ω).prod) (commonGaussian 4) ∧
        (∫ ω, (xs.map fun i => F i ω).prod ∂(commonGaussian 4)) =
          pairingSum (fun i j => ∑ k : S, w i k * (((1/2:ℝ)):ℂ) * w j k) xs := by
    simpa only [he] using half_coordinates S w xs
  have hp (i j : α) :
      (∫ ω, F i ω * F j ω ∂(commonGaussian 4)) = ∑ k : S, w i k * (((1/2:ℝ)):ℂ) * w j k := by
    simpa [pairingSum, CurvatureWick.matchings] using (hw [i, j]).2
  refine ⟨(hw l).1, (hw l).2.trans ?_⟩
  simp only [hp]

end UV.HeatLinkMaxwell