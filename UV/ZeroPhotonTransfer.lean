import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! The mobile Pauli–Fierz kinetic square on the realification of a
common invariant finite-particle domain. Completeness is not assumed.
The adjoint and commutator laws refer only to this domain. -/

noncomputable section
open scoped InnerProductSpace

namespace UV.MobilePhoton

structure Core (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  v : H
  a : Fin 3 → H →ₗ[ℝ] H
  c : Fin 3 → H →ₗ[ℝ] H
  K : Fin 3 → H →ₗ[ℝ] H
  γ : ℝ
  unit : ⟪v, v⟫_ℝ = 1
  annihilate : ∀ i, a i v = 0
  rest : ∀ i, K i v = 0
  adj : ∀ i x y, ⟪c i x, y⟫_ℝ = ⟪x, a i y⟫_ℝ
  ccr : ∀ i j x, a i (c j x) = c j (a i x) + (if i = j then γ else 0) • x
  transverse : ∑ i, K i (c i v) = 0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Core H)

def one (P : Fin 3 → ℝ) : H := ∑ i, P i • D.c i D.v

def pair : H := ∑ i, D.c i (D.c i D.v)

def kinetic (p e : ℝ) (i : Fin 3) (x : H) : H :=
  p • x - D.K i x - e • (D.a i x + D.c i x)

/-- H_f kills the vacuum. Each repeated kinetic factor includes its
equal-mark contraction. -/
def onVacuum (P : Fin 3 → ℝ) (e m M c : ℝ) : H :=
  (M + e ^ 2 * c) • D.v + (1 / (2 * m) : ℝ) •
    ∑ i, kinetic D (P i) e i (kinetic D (P i) e i D.v)

def mean (P : Fin 3 → ℝ) (e m M c : ℝ) : ℝ :=
  M + (∑ i, P i ^ 2) / (2 * m) + e ^ 2 * (c + 3 * D.γ / (2 * m))

def variance (P : Fin 3 → ℝ) (e m : ℝ) : ℝ :=
  e ^ 2 * D.γ * (∑ i, P i ^ 2) / m ^ 2 + 3 * e ^ 4 * D.γ ^ 2 / (2 * m ^ 2)

theorem one_contraction (i j : Fin 3) :
    ⟪D.c i D.v, D.c j D.v⟫_ℝ = if i = j then D.γ else 0 := by
  rw [D.adj, D.ccr, D.annihilate, map_zero, zero_add,
    real_inner_smul_right, D.unit, mul_one]

theorem vacuum_one (i : Fin 3) : ⟪D.v, D.c i D.v⟫_ℝ = 0 := by
  rw [real_inner_comm, D.adj, D.annihilate, inner_zero_right]

theorem vacuum_pair (i : Fin 3) : ⟪D.v, D.c i (D.c i D.v)⟫_ℝ = 0 := by
  rw [real_inner_comm, D.adj, D.annihilate, inner_zero_right]

theorem mixed_contraction (i j : Fin 3) :
    ⟪D.c i D.v, D.c j (D.c j D.v)⟫_ℝ = 0 := by
  rw [D.adj, D.ccr, D.ccr, D.annihilate, map_zero, zero_add, map_smul,
    inner_add_right, real_inner_smul_right, vacuum_one, mul_zero, add_zero]

theorem pair_contraction (i j : Fin 3) :
    ⟪D.c i (D.c i D.v), D.c j (D.c j D.v)⟫_ℝ =
      if i = j then 2 * D.γ ^ 2 else 0 := by
  rw [D.adj, D.ccr, D.ccr, D.annihilate, map_zero, zero_add, map_smul,
    inner_add_right, real_inner_smul_right, one_contraction]
  split <;> ring

theorem one_square (P : Fin 3 → ℝ) :
    ⟪one D P, one D P⟫_ℝ = D.γ * ∑ i, P i ^ 2 := by
  simp only [one, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    one_contraction]
  norm_num [Fin.sum_univ_three]
  ring

theorem pair_square : ⟪pair D, pair D⟫_ℝ = 6 * D.γ ^ 2 := by
  simp only [pair, sum_inner, inner_sum, pair_contraction]
  norm_num [Fin.sum_univ_three]
  ring

theorem one_pair (P : Fin 3 → ℝ) : ⟪one D P, pair D⟫_ℝ = 0 := by
  simp [one, pair, sum_inner, inner_sum, real_inner_smul_left, mixed_contraction]

theorem kinetic_square (p e : ℝ) (i : Fin 3) :
    kinetic D p e i (kinetic D p e i D.v) =
      (p ^ 2 + e ^ 2 * D.γ) • D.v + (-2 * e * p) • D.c i D.v +
      e • D.K i (D.c i D.v) + e ^ 2 • D.c i (D.c i D.v) := by
  simp only [kinetic, D.rest, D.annihilate, sub_zero, zero_add, map_sub, map_smul,
    D.ccr, if_true, map_zero]
  module

theorem square_sum (P : Fin 3 → ℝ) (e : ℝ) :
    (∑ i, kinetic D (P i) e i (kinetic D (P i) e i D.v)) =
      ((∑ i, P i ^ 2) + 3 * e ^ 2 * D.γ) • D.v +
      (-2 * e) • one D P + e ^ 2 • pair D := by
  simp only [kinetic_square, Finset.sum_add_distrib, ← Finset.smul_sum,
    D.transverse, smul_zero, add_zero]
  simp only [one, pair, Fin.sum_univ_three]
  module

theorem centered (P : Fin 3 → ℝ) (e m M c : ℝ) (hm : 0 < m) :
    onVacuum D P e m M c - mean D P e m M c • D.v =
      (-(e / m)) • one D P + (e ^ 2 / (2 * m)) • pair D := by
  rw [onVacuum, square_sum, mean]
  match_scalars <;> field_simp <;> ring

theorem vacuum_expectation (P : Fin 3 → ℝ) (e m M c : ℝ) (hm : 0 < m) :
    ⟪D.v, onVacuum D P e m M c⟫_ℝ = mean D P e m M c := by
  have h := congrArg (fun x : H => ⟪D.v, x⟫_ℝ) (centered D P e m M c hm)
  simpa [inner_sub_right, inner_add_right, real_inner_smul_right, D.unit, one, pair,
    inner_sum, vacuum_one, vacuum_pair, sub_eq_zero] using h

theorem vacuum_variance (P : Fin 3 → ℝ) (e m M c : ℝ) (hm : 0 < m) :
    ‖onVacuum D P e m M c - mean D P e m M c • D.v‖ ^ 2 = variance D P e m := by
  have hz : ⟪pair D, one D P⟫_ℝ = 0 := by rw [real_inner_comm, one_pair]
  rw [centered D P e m M c hm, ← real_inner_self_eq_norm_sq, variance]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    one_pair, hz, one_square, pair_square]
  field_simp
  ring

theorem variance_pos (P : Fin 3 → ℝ) {e m : ℝ} (he : e ≠ 0)
    (hm : 0 < m) (hγ : 0 < D.γ) : 0 < variance D P e m := by
  unfold variance
  positivity

theorem no_vacuum_eigenvalue (P : Fin 3 → ℝ) {e m : ℝ} (M c : ℝ)
    (he : e ≠ 0) (hm : 0 < m) (hγ : 0 < D.γ) (E : ℝ) :
    onVacuum D P e m M c ≠ E • D.v := by
  intro h
  have ha := vacuum_expectation D P e m M c hm
  rw [h, real_inner_smul_right, D.unit, mul_one] at ha
  have hv := vacuum_variance D P e m M c hm
  rw [h, ha, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hv
  exact (variance_pos D P he hm hγ).ne hv

end UV.MobilePhoton
