import UV.PhysicalHoppingContinuum
import UV.PhysicalHoppingTorus

/-! The ordinary determinant retains both starting bands, with coefficient
(-1)^(n+1)/(n+2) for a loop of n+2 hops. Its powers of g are already inside
each Fourier word. Odd lengths have zero coefficient. -/
noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath

def evenLogFactor (n : ℕ) : ℂ :=
  if (n+2)%2 = 0 then (-1:ℂ)^(n+1)/(n+2:ℂ) else 0

theorem evenLogFactor_bound (n : ℕ) : ‖evenLogFactor n‖ ≤ 1 := by
  unfold evenLogFactor
  split
  · rw [norm_div,norm_pow,norm_neg,norm_one,one_pow]
    have he : ‖(n+2:ℂ)‖ = n+2 := by
      rw [← show ((n+2:ℝ):ℂ) = n+2 by push_cast; rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    rw [he]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  · simp

theorem evenLogFactor_band {M : ℕ} (mk : Fin M → ElectricMark) (n : ℕ) (m σ g : ℝ) :
    markedLogFourier mk m σ g (n+1) = evenLogFactor n * (g:ℂ)^(n+2) *
      ∑ s : Bool, markedBandFourier mk n m σ s := by
  simp only [markedLogFourier,evenLogFactor]
  split
  · push_cast
    ring
  · ring

variable {V : Type*} [Fintype V] [DecidableEq V]
    {Y : Type*} [MeasurableSpace Y] {D : (V → ℕ) → Type*} [∀ N, Fintype (D N)]

/-- Each starting-band choice has its own signed Fourier integrand. The
constant includes Fourier normalizations, the coupling at fixed electric
order, symmetry factors and any fixed readouts on external probes. -/
def sewnLogGraph (C : ℂ) (F : (V → Bool) → (N : V → ℕ) → D N → Y → ℂ)
    (N : V → ℕ) (f : D N) (y : Y) : ℂ :=
  C * (∏ v, evenLogFactor (N v)) * ∑ s, F s N f y

theorem sewnLogGraph_absolute (μ : Measure Y) (C : ℂ)
    (F : (V → Bool) → (N : V → ℕ) → D N → Y → ℂ)
    (h : ∀ s, (∀ N f, Integrable (F s N f) μ) ∧
      Summable (fun N => ∑ f : D N, ∫ y, ‖F s N f y‖ ∂μ)) :
    (∀ N f, Integrable (sewnLogGraph C F N f) μ) ∧
      Summable (fun N => ∑ f : D N, ∫ y, ‖sewnLogGraph C F N f y‖ ∂μ) := by
  have hI N f : Integrable (sewnLogGraph C F N f) μ :=
    (integrable_finset_sum _ (fun s _ => (h s).1 N f)).const_mul _
  refine ⟨hI,?_⟩
  have hsum : Summable (fun N => ∑ s, ∑ f : D N, ∫ y, ‖F s N f y‖ ∂μ) :=
    summable_sum (fun s _ => (h s).2)
  apply (hsum.mul_left ‖C‖).of_nonneg_of_le
    (fun _ => sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  intro N
  dsimp only
  rw [sum_comm (f := fun s (f : D N) => ∫ y, ‖F s N f y‖ ∂μ),mul_sum]
  apply sum_le_sum
  intro f _
  have hi (s) (_ : s ∈ univ) := ((h s).1 N f).norm
  rw [←integral_finset_sum _ hi,←integral_const_mul]
  apply integral_mono (hI N f).norm ((integrable_finset_sum _ hi).const_mul _)
  intro y
  simp only [sewnLogGraph,norm_mul,norm_prod]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => evenLogFactor_bound _)))
    (norm_sum_le _ _) (norm_nonneg _) (norm_nonneg _)

end UV.SectorPlane.OrderedTwoBandPath
