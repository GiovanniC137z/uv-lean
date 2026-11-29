import UV.ContinueTwoBandSwitchedVacuum
import UV.ContinueOrderedTorusDepth

/-! The switched vacuum determinant on the full finite slab and its
quantitative bound at a shared depth. -/

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate Topology

namespace UV.SectorPlane

variable (T : ℝ) {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m g : ℝ} (hg : |g| < m) (q : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1)

def switchedSlabLog : ℂ := -(∑' n : ℕ,
  switchedSlabCycle T hA hφ ((abs_nonneg g).trans hg.le) q g hσ h₁ h₂ h₃ h hh hb n / (n+1))

theorem switched_slab_determinant {I : Type*} [DecidableEq I]
    (b : HilbertBasis I ℂ (Lp ℂ 2 (twoBandSlabMeasure T L₁ L₂ L₃))) :
    let μ := twoBandSlabMeasure T L₁ L₂ L₃
    let K := fun u => switchSlabInput (twoBandBoundedSlabHop u hA hφ ((abs_nonneg g).trans hg.le) q g hσ h₁ h₂ h₃) h hh hb
    let U := SlabKernel.operator μ (K true)
    let V := SlabKernel.operator μ (K false)
    let L := switchedSlabLog T hA hφ hg q hσ h₁ h₂ h₃ h hh hb
    Summable (fun n : ℕ => ‖switchedSlabCycle T hA hφ ((abs_nonneg g).trans hg.le) q g hσ h₁ h₂ h₃ h hh hb n/(n+1)‖) ∧
      schurNuclearDet (fun i => V.adjoint (b i)) (fun i => U (b i)) = Complex.exp L := by
  intro μ K U V L
  letI := twoBand_slab_basis_countable T L₁ L₂ L₃ b
  have hm := (abs_nonneg g).trans_lt hg
  have hk (u : Bool) : ‖SlabKernel.operator μ (K u)‖ ≤ |g|/m := by
    obtain ⟨hr,hc⟩ := twoBand_slab_operator_schur_budget u T hA hφ hm q g hσ h₁ h₂ h₃
    obtain ⟨hr',hc'⟩ := switch_slab_budget μ _ h hh hb hr hc
    exact SlabKernel.schur_test _ _ (by positivity) hr' hc'
  have hl : |g|/m < 1 := (div_lt_one hm).mpr hg
  have hpos := div_nonneg (abs_nonneg g) hm.le
  have hr : ‖V‖*‖U‖ < 1 := (mul_le_mul (hk _) (hk _) (norm_nonneg _) hpos).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left hpos hl hl.le)
  have hU := SlabKernel.operator_square_columns μ (K true) b
  have hV := SlabKernel.operator_square_columns μ (K false) b
  have htrace := twoBand_hilbert_schmidt_det_limit b V U (SlabKernel.square_adjoint_columns b V hV) hU hr
  have e (n : ℕ) : schurCycleTrace b V U n =
      switchedSlabCycle T hA hφ hm.le q g hσ h₁ h₂ h₃ h hh hb n := schur_cycle_position μ b (K true) (K false) n
  obtain ⟨hs,ht⟩ := htrace
  refine ⟨by simpa only [e] using hs,?_⟩
  have hlim := (twoBand_fredholm_independent_sections b b V U hV hU).comp tendsto_atTop_diagonal
  exact tendsto_nhds_unique hlim (by simpa only [e] using ht)

theorem switched_slab_positive
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x)) :
    let L := switchedSlabLog T hA hφ hg q hσ h₁ h₂ h₃ h hh hb
    Complex.exp L = (Real.exp L.re : ℂ) ∧ 0 < (Complex.exp L).re := by
  intro L
  let C := switchedSlabCycle T hA hφ ((abs_nonneg g).trans hg.le) q g hσ h₁ h₂ h₃ h hh hb
  have he (n : ℕ) : conj (C n) = C n :=
    (switched_slab_cycle_real T hA hφ _ q g hσ h₁ h₂ h₃ h hh hb hp n).symm
  have hL : conj L = L := by
    change conj (-(∑' n : ℕ, C n / (n+1))) = _
    simp only [map_neg,Complex.conj_tsum,map_div₀,he,map_add,map_natCast,map_one]
    rfl
  have hi : L.im = 0 := by have e := congrArg Complex.im hL; simp at e; linarith
  have hc : (L.re:ℂ) = L := Complex.ext rfl (by simp [hi])
  have hx : Complex.exp L = (Real.exp L.re : ℂ) := by rw [Complex.ofReal_exp,hc]
  exact ⟨hx,hx ▸ Real.exp_pos _⟩

end UV.SectorPlane
