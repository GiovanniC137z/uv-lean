import UV.PauliCutBasis
import UV.RevisionGaussExchange

/-! A single real transverse polarization at rest. Keep the direct
coefficient and the intermediate-energy correction in the same mode. -/
noncomputable section
open Real MeasureTheory Matrix UV.PauliCut
namespace UV.RestContact

def sigma (k : Fin 3 → ℝ) : Two :=
  !![(k 2:ℂ), (k 0:ℂ) - Complex.I*k 1;
     (k 0:ℂ) + Complex.I*k 1, -(k 2:ℂ)]

def size (s : Fin 2 → ℂ) := Complex.normSq (s 0)+Complex.normSq (s 1)

theorem spin (k : Fin 3 → ℝ) (s : Fin 2 → ℂ) :
    size (sigma k *ᵥ s) = (∑ i, k i ^ 2) * size s := by
  simp [sigma,size,mulVec,dotProduct,Fin.sum_univ_succ,Complex.normSq_apply]
  ring

theorem spin_product (k ε : Fin 3 → ℝ) (s : Fin 2 → ℂ)
    (hu : ∑ i, ε i ^ 2 = 1) (hs : size s = 1) :
    size ((sigma k * sigma ε) *ᵥ s) = ∑ i, k i ^ 2 := by
  rw [←mulVec_mulVec,spin,spin,hu,hs,mul_one,mul_one]

/-- The repeated-node coefficient at (0,r²,0) contains the derivative
at zero. The derivative cancels in the complete contact. -/
theorem direct {r : ℝ} (hr : 0<r) (f : ℝ → ℝ) :
    deriv f 0 + r^2 * (((f (r^2)-f 0)/r^2-deriv f 0)/r^2) =
    (f (r^2)-f 0)/r^2 := by
  rw [mul_div_cancel₀ _ (by positivity)]
  ring

theorem correction {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ᵐ N ∂μ, 0≤N) {r Δ : ℝ} (hr : 0<r) (hd : 0<Δ) :
    let d := Δ/r^2
    Integrable (fun N => (r+Δ+N)⁻¹) μ ∧
    (d-r^2*d^2*(∫ N, (r+Δ+N)⁻¹ ∂μ))/(2*r) =
      d/(2*r)*(∫ N, (r+N)/(r+Δ+N) ∂μ) ∧
    d/(2*(r+Δ)) ≤ d/(2*r)*(∫ N, (r+N)/(r+Δ+N) ∂μ) := by
  intro d
  have hi : Integrable (fun N => (r+Δ+N)⁻¹) μ := by
    apply Integrable.mono' (integrable_const (r+Δ)⁻¹)
      (by apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards [hn] with N hN
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by linarith)
  have eq : (∫ N, (r+N)/(r+Δ+N) ∂μ) = 1-Δ*(∫ N, (r+Δ+N)⁻¹ ∂μ) := by
    have h := integral_sub (integrable_const (1:ℝ)) (hi.const_mul Δ)
    rw [integral_const,show μ.real Set.univ = 1 by simp,one_smul,integral_const_mul] at h
    rw [←h]
    apply integral_congr_ae
    filter_upwards [hn] with N hN
    field_simp
    ring
  have upper : (∫ N, (r+Δ+N)⁻¹ ∂μ) ≤ (r+Δ)⁻¹ := by
    have h := integral_mono_ae hi (integrable_const (r+Δ)⁻¹) (hn.mono
      (fun N hN => inv_anti₀ (by positivity : 0<r+Δ) (show r+Δ ≤ r+Δ+N by linarith)))
    simpa using h
  rw [eq]
  refine ⟨hi,?_,?_⟩
  · unfold d;field_simp
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left upper hd.le) 1)
      (by unfold d; positivity : 0 ≤ d/(2*r)))
    apply le_of_eq
    field_simp
    ring

end UV.RestContact
