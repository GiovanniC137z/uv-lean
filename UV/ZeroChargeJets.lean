import UV.ZeroShiftedJets

/-! Formal charge coefficients.  All products are ordinary Cauchy
products. Multiplication and division are checked through degree four,
without a convergence hypothesis for the infinite perturbation series. -/

noncomputable section
namespace UV.MarkedRay

set_option maxHeartbeats 1200000

abbrev Series := ℕ → ℝ

def cauchy (f g : Series) (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i * g (n-i)

def power (f : Series) : ℕ → Series
  | 0 => fun n => if n = 0 then 1 else 0
  | j + 1 => cauchy f (power f j)

def expOrder (f : Series) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), power f j n / (Nat.factorial j : ℝ)

theorem exp_second (f : Series) (h₀ : f 0 = 0) (h₁ : f 1 = 0) : expOrder f 2 = f 2 := by
  norm_num [expOrder, power, cauchy, Finset.sum_range_succ, Nat.factorial, h₀, h₁]

theorem exp_fourth (f : Series) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    expOrder f 4 = f 4 + (1/2:ℝ) * f 2 ^ 2 := by
  norm_num [expOrder, power, cauchy, Finset.sum_range_succ, Nat.factorial, h₀, h₁]
  ring

theorem extract_exponential (f : ℝ → ℝ → Series) (h₀ : ∀ x y, f x y 0 = 0)
    (h₁ : ∀ x y, f x y 1 = 0) (a b c d A B C D : ℝ)
    (h₂ : ∀ x y, f x y 2 = linearSlots a b c d x y)
    (h₄ : ∀ x y, f x y 4 = linearSlots A B C D x y) :
    extractSlots (fun x y => expOrder (f x y) 2) = d ∧
    extractSlots (fun x y => expOrder (f x y) 4) = D + a*d + b*c := by
  have h2 (x y : ℝ) := exp_second (f x y) (h₀ x y) (h₁ x y)
  have h4 (x y : ℝ) := exp_fourth (f x y) (h₀ x y) (h₁ x y)
  simp only [h2,h4,h₂,h₄,shifted_pair,shifted_product,and_self]

/-- For the connected correction the zero-order Maxwell term has
already been split off. Only the order-two vacuum coefficient survives
the common normalization. -/
theorem vacuum_division (vacuum G : Series) (h₀ : vacuum 0 = 1) (h₁ : vacuum 1 = 0)
    (g₀ : G 0 = 0) (g₁ : G 1 = 0) :
    G 2 = cauchy vacuum G 2 ∧ G 4 = cauchy vacuum G 4 - vacuum 2 * G 2 := by
  norm_num [cauchy, Finset.sum_range_succ, h₀, h₁, g₀, g₁]

/-- If H is the inverse of the complete G through fourth order,
the proper response C⁻¹ - H has the indicated fourth coefficient.
No restrictions are imposed on the independent cubic coefficient. -/
theorem inverse_series (G H : Series) (hc : G 0 ≠ 0) (hg : G 1 = 0)
    (h₀ : cauchy G H 0 = 1) (h₁ : cauchy G H 1 = 0)
    (h₂ : cauchy G H 2 = 0) (h₄ : cauchy G H 4 = 0) :
    -H 4 = G 4 / G 0 ^ 2 - G 2 ^ 2 / G 0 ^ 3 := by
  norm_num [cauchy, Finset.sum_range_succ, hg] at h₀ h₁ h₂ h₄
  have he : H 1 = 0 := (mul_eq_zero.mp h₁).resolve_left hc
  rw [he, mul_zero, add_zero] at h₄
  field_simp
  linear_combination -(G 0)^2 * h₄ + G 2 * G 0 * h₂ +
    (G 4 * G 0 - G 2 ^ 2) * h₀

end UV.MarkedRay
