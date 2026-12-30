import UV.MovingSeamMaxInnovation

/-! A uniform estimate against single-radius tests controls the positive conditional excess, hence applies to all past-dependent multipliers. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {G : Grid Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Kernel ℝ ℝ} [IsMarkovKernel K] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {i : ℕ} {φ σ : ℝ → ℝ}
variable {τ η F A : ℝ}

def Variation (ρ : Measure ℝ) (P : Measure (ℝ × ℝ)) (φ σ : ℝ → ℝ) (τ η : ℝ) :=
  ∀ g : ℝ → ℝ, Measurable g → (∀ x, g x ∈ Icc (0:ℝ) 1) →
    (∫ q, g q.1 * (move φ q.1 q.2)^2 ∂P) ≤
      2 * τ * (∫ x, g x * (σ x)^2 ∂ρ) + η

theorem small_interval {g : Ω → ℝ} (m : Measurable g) (h : ∀ x, g x ∈ Icc (0:ℝ) A) :
    Small g :=
  ⟨m,A,fun x => (abs_of_nonneg (h x).1).trans_le (h x).2⟩

def second (K : Kernel ℝ ℝ) (φ : ℝ → ℝ) :=
  average K (fun q => (move φ q.1 q.2)^2)

def excess (K : Kernel ℝ ℝ) (φ σ : ℝ → ℝ) (τ x : ℝ) :=
  max (second K φ x - 2*τ*(σ x)^2) 0

theorem Small.second (h : Small φ) (K : Kernel ℝ ℝ) [IsMarkovKernel K] :
    Small (Maximal.second K φ) := (h.move.pow 2).average K

theorem Small.excess (h : Small φ) (K : Kernel ℝ ℝ) [IsMarkovKernel K] (hσ : Small σ) (τ : ℝ) :
    Small (Maximal.excess K φ σ τ) := by
  have ht := (h.second K).sub ((constant (2*τ)).mul (hσ.pow 2))
  obtain ⟨C,hC,hb⟩ := ht.bound
  refine ⟨ht.m.max measurable_const,C,fun x => ?_⟩
  rw [Maximal.excess,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hb _)) hC

theorem Variation.excess_bound (v : Variation ρ (ρ ⊗ₘ K) φ σ τ η)
    (hφ : Small φ) (hσ : Small σ) : (∫ x, excess K φ σ τ x ∂ρ) ≤ η := by
  let g := fun x => if 2*τ*(σ x)^2 ≤ second K φ x then (1:ℝ) else 0
  have hm : Measurable g := Measurable.ite (measurableSet_le
    (measurable_const.mul (hσ.m.pow_const _)) (hφ.second K).m) measurable_const measurable_const
  have hg : ∀ x, g x ∈ Icc (0:ℝ) 1 := by intro x; unfold g; split <;> simp
  have hx := small_interval hm hg
  have hv := v g hm hg
  have he (x : ℝ) : excess K φ σ τ x = g x * second K φ x - 2*τ * (g x * (σ x)^2) := by
    unfold excess g
    split_ifs with he
    · rw [max_eq_left (sub_nonneg.mpr he),one_mul,one_mul]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge he)),zero_mul,zero_mul,mul_zero,sub_zero]
  have hj : Small (fun q : ℝ × ℝ => g q.1 * (move φ q.1 q.2)^2) :=
    (hx.comp measurable_fst).mul (hφ.move.pow 2)
  rw [Measure.integral_compProd (hj.integrable _)] at hv
  simp_rw [integral_const_mul] at hv
  simp_rw [he]
  rw [integral_sub ((hx.mul (hφ.second K)).integrable _)
    (((hx.mul (hσ.pow 2)).integrable _).const_mul _),integral_const_mul]
  exact sub_le_iff_le_add'.mpr hv

end UV.MovingChargedDepth.Maximal
