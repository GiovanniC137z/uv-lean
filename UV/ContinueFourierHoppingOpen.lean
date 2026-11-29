import UV.ContinueFourierHoppingLoop

/-! Amputated endpoints have a fixed entering momentum. There are n spatial
hops and n+1 oriented time intervals, even on a line with no spatial hops. -/

noncomputable section
open MeasureTheory

namespace UV.SectorPlane

structure HoppingFourierOpen (n : ℕ) where
  time : Fin (n+1) → HoppingCarrierSlot
  space : Fin n → HoppingSpatialSlot
  entering : ℝ × Spatial

def HoppingFourierOpen.weight {n} (L : HoppingFourierOpen n) := ∏ j, (L.time j).weight

def HoppingFourierOpen.valid {n} (L : HoppingFourierOpen n) (m : ℝ) (M : ℕ) : Prop :=
  (∀ j, |(L.time j).signedMass|=m) ∧ (∑ j, (L.time j).degree) ≤ M ∧ (∑ j, (L.space j).degree) ≤ M

def HoppingFourierOpen.word {n} (L : HoppingFourierOpen n) (g σ : ℝ) : ℂ :=
  (g:ℂ)^n*((∏ j, (L.time j).value L.entering.1)*((∏ j, (L.space j).value σ L.entering.2 : ℝ):ℂ))

def hoppingOpenBudget (m : ℝ) {σ : ℝ} (hσ : 0<σ) (M : ℕ) : ℝ :=
  m⁻¹*(hoppingOrderConstant m M)^M*(hoppingSpatialBudget hσ M)^M

theorem hopping_open_budget_nonneg {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (M : ℕ) :
    0 ≤ hoppingOpenBudget m hσ M := by
  have h₁ := zero_le_one.trans (hopping_order_constant_one m M)
  have h₂ := zero_le_one.trans (hopping_spatial_budget_one hσ M)
  unfold hoppingOpenBudget
  positivity

/-- The bound is uniform in entering, routed and shifted Fourier
momenta. For n=0 there is no Gaussian and the remaining scalar time
slot may contain all the Coulomb ends. -/
theorem HoppingFourierOpen.absolute_cost {n : ℕ} (L : HoppingFourierOpen n) {m σ : ℝ} (hm : 0<m) (hσ : 0<σ)
    (g : ℝ) {M : ℕ} (hL : L.valid m M) :
    ‖L.word g σ‖ ≤ (hoppingOpenBudget m hσ M * (|g|/m)^n)*L.weight := by
  let T := List.ofFn L.time
  let S := List.ofFn L.space
  have hm' : ∀ t ∈ T, |HoppingCarrierSlot.signedMass t|=m := by
    simp only [T,List.mem_ofFn]; rintro t ⟨j,rfl⟩; exact hL.1 j
  have ht := hopping_open_frequency_bound hm T hm'
    (M := M) (by simpa only [hoppingLoopDegree,T,List.map_ofFn,List.sum_ofFn,Function.comp_def] using hL.2.1) L.entering.1
  have hs : hoppingSpatialDegree S ≤ M := by simpa only [S,hoppingSpatialDegree,List.map_ofFn,List.sum_ofFn,Function.comp_def] using hL.2.2
  have hS := (hopping_spatial_product_sup hσ S hs L.entering.2).trans (pow_le_pow_right₀ (hopping_spatial_budget_one hσ _) hs)
  simp only [hoppingLoopValue,hoppingLoopWeight,T,List.map_ofFn,List.prod_ofFn,Function.comp_def,List.length_ofFn] at ht
  simp only [hoppingSpatialProduct,S,List.map_ofFn,List.prod_ofFn,Function.comp_def] at hS
  simp only [word,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  change |g|^n * (_ * ‖(∏ j, (L.space j).value σ L.entering.2 : ℝ)‖) ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul ht hS (norm_nonneg _) ((norm_nonneg _).trans ht))
    (pow_nonneg (abs_nonneg _) _)).trans_eq
  rw [div_pow,pow_succ]
  unfold hoppingOpenBudget weight
  ring

theorem HoppingFourierOpen.zero_hops (L : HoppingFourierOpen 0) (g σ : ℝ) :
    L.word g σ = (L.time 0).value L.entering.1 := by
  simp [word]

end UV.SectorPlane
