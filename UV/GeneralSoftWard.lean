import UV.WardGrowth
import UV.CliffordWard

/-! The soft Ward identity for arbitrary differentiable radial profiles,
derived for every jointly continuous compatible vertex. The exact radial
and transverse norms use the Clifford relations in an arbitrary C*-algebra. -/

noncomputable section
open Filter Set
open scoped Topology BigOperators

namespace UV

variable {ι A : Type*} [Fintype ι]
  [NormedRing A] [NormedAlgebra ℂ A]

def radialInverseSymbol (γ : ι → A) (Ac : ℝ → ℝ) (m : ℝ) (p : ι → ℝ) : A :=
  (Ac (∑ i, p i ^ 2) : ℂ) •
    (Complex.I • cliffordSlash γ p + (m : ℂ) • (1 : A))

def radialSoftVertex (γ : ι → A) (Ac Ap : ℝ → ℝ) (m : ℝ)
    (p : ι → ℝ) (i : ι) : A :=
  (Complex.I * (Ac (∑ j, p j ^ 2) : ℂ)) • γ i +
    ((2 * p i * Ap (∑ j, p j ^ 2) : ℝ) : ℂ) •
      (Complex.I • cliffordSlash γ p + (m : ℂ) • (1 : A))

theorem cliffordSlash_affine (γ : ι → A) (p n : ι → ℝ) (h : ℝ) :
    cliffordSlash γ (fun i => p i + h * n i) =
      cliffordSlash γ p + (h : ℂ) • cliffordSlash γ n := by
  simp only [cliffordSlash, Complex.ofReal_add, Complex.ofReal_mul,
    add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem radialInverseSymbol_direction_hasDerivAt (γ : ι → A)
    {Ac : ℝ → ℝ} (m : ℝ) (p n : ι → ℝ) {Ap : ℝ}
    (hA : HasDerivAt Ac Ap (∑ i, p i ^ 2)) :
    HasDerivAt (fun h : ℝ => radialInverseSymbol γ Ac m (fun i => p i + h * n i))
      ((Complex.I * (Ac (∑ i, p i ^ 2) : ℂ)) • cliffordSlash γ n +
        ((2 * (∑ i, p i * n i) * Ap : ℝ) : ℂ) •
          (Complex.I • cliffordSlash γ p + (m : ℂ) • (1 : A))) 0 := by
  have hq : HasDerivAt (fun h : ℝ => ∑ i, (p i + h * n i) ^ 2)
      (2 * ∑ i, p i * n i) 0 := by
    have hh := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
      (((hasDerivAt_id (0 : ℝ)).mul_const (n i)).const_add (p i)).pow 2)
    convert hh using 1
    · funext h
      simp only [Finset.sum_apply, Pi.pow_apply, id_eq]
    · norm_num [Finset.mul_sum, mul_assoc]
  have hA' : HasDerivAt Ac Ap ((fun h : ℝ => ∑ i, (p i + h * n i) ^ 2) 0) := by
    simpa using hA
  have hAc := hA'.comp (0 : ℝ) hq
  have hD : HasDerivAt
      (fun h : ℝ => Complex.I • cliffordSlash γ (fun i => p i + h * n i) +
        (m : ℂ) • (1 : A)) (Complex.I • cliffordSlash γ n) 0 := by
    have heq : (fun h : ℝ => Complex.I • cliffordSlash γ (fun i => p i + h * n i) +
        (m : ℂ) • (1 : A)) =
        (fun h => (Complex.I • cliffordSlash γ p + (m : ℂ) • (1 : A)) +
          h • (Complex.I • cliffordSlash γ n)) := by
      funext h
      have hsmul : h • (Complex.I • cliffordSlash γ n) =
          (h : ℂ) • (Complex.I • cliffordSlash γ n) :=
        (IsScalarTower.algebraMap_smul ℂ h (Complex.I • cliffordSlash γ n)).symm
      rw [cliffordSlash_affine, hsmul]
      rw [smul_add, smul_comm Complex.I (h : ℂ)]
      exact add_right_comm _ _ _
    rw [heq]
    simpa only [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.I • cliffordSlash γ n)).const_add
        (Complex.I • cliffordSlash γ p + (m : ℂ) • (1 : A))
  have h := hAc.ofReal_comp.fun_smul hD
  simp only [Function.comp_def, zero_mul, add_zero] at h
  convert h using 1
  push_cast
  module

theorem continuous_radial_ward_direction (γ : ι → A) {Ac : ℝ → ℝ} (m : ℝ)
    (Γ : ι → (ι → ℝ) → (ι → ℝ) → A)
    (hward : ∀ p' p, (∑ i, ((p' i - p i : ℝ) : ℂ) • Γ i p' p) =
      radialInverseSymbol γ Ac m p' - radialInverseSymbol γ Ac m p)
    (p n : ι → ℝ) {Ap : ℝ} (hA : HasDerivAt Ac Ap (∑ i, p i ^ 2))
    (hcont : ∀ i, ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) => Γ i q.1 q.2) (p, p)) :
    (∑ i, (n i : ℂ) • Γ i p p) =
      (Complex.I * (Ac (∑ i, p i ^ 2) : ℂ)) • cliffordSlash γ n +
        ((2 * (∑ i, p i * n i) * Ap : ℝ) : ℂ) •
          (Complex.I • cliffordSlash γ p + (m : ℂ) • (1 : A)) := by
  let G : ℝ → A := fun h => ∑ i, (n i : ℂ) • Γ i (fun j => p j + h * n j) p
  have hG : ContinuousAt G 0 := by
    apply tendsto_finset_sum
    intro i _
    have hp : ContinuousAt (fun h : ℝ => ((fun j => p j + h * n j), p)) 0 := by
      fun_prop
    have hc : ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) => Γ i q.1 q.2)
        ((fun j => p j + 0 * n j), p) := by simpa using hcont i
    have hh : ContinuousAt (fun h : ℝ => Γ i (fun j => p j + h * n j) p) 0 :=
      hc.tendsto.comp hp.tendsto
    exact (hh.const_smul (n i : ℂ)).tendsto
  have hw : ∀ h : ℝ, h • G h =
      radialInverseSymbol γ Ac m (fun i => p i + h * n i) -
        radialInverseSymbol γ Ac m (fun i => p i + 0 * n i) := by
    intro h
    simpa only [G, zero_mul, add_zero, add_sub_cancel_left,
      Complex.ofReal_mul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      Finset.smul_sum, smul_smul] using hward (fun i => p i + h * n i) p
  have hh := continuous_ward_direction_diagonal hG
    (radialInverseSymbol_direction_hasDerivAt γ m p n hA) hw
  simpa only [G, zero_mul, add_zero] using hh

theorem continuous_radial_ward_diagonal [DecidableEq ι] (γ : ι → A) {Ac Ap : ℝ → ℝ} (m : ℝ)
    (Γ : ι → (ι → ℝ) → (ι → ℝ) → A)
    (hward : ∀ p' p, (∑ i, ((p' i - p i : ℝ) : ℂ) • Γ i p' p) =
      radialInverseSymbol γ Ac m p' - radialInverseSymbol γ Ac m p)
    (p : ι → ℝ) (hA : HasDerivAt Ac (Ap (∑ i, p i ^ 2)) (∑ i, p i ^ 2))
    (hcont : ∀ i, ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) => Γ i q.1 q.2) (p, p))
    (i : ι) : Γ i p p = radialSoftVertex γ Ac Ap m p i := by
  have hh := continuous_radial_ward_direction γ m Γ hward p (Pi.single i 1) hA hcont
  simpa [radialSoftVertex, cliffordSlash, Pi.single_apply] using hh

theorem radialInverseSymbol_inverse_profile (γ : ι → A) (F : ℝ → ℝ)
    (m : ℝ) (p : ι → ℝ) :
    radialInverseSymbol γ (fun u => (F u)⁻¹) m p = cliffordInverseSymbol γ F m p := by
  unfold radialInverseSymbol cliffordInverseSymbol
  push_cast
  module

theorem radialSoftVertex_contraction (γ : ι → A) (Ac Ap : ℝ → ℝ) (m : ℝ)
    (p v : ι → ℝ) :
    (∑ i, (v i : ℂ) • radialSoftVertex γ Ac Ap m p i) =
      (Complex.I * (Ac (∑ i, p i ^ 2) : ℂ)) • cliffordSlash γ v +
        ((2 * (∑ i, p i * v i) * Ap (∑ i, p i ^ 2) : ℝ) : ℂ) •
          (Complex.I • cliffordSlash γ p + (m : ℂ) • (1 : A)) := by
  have hfirst : (∑ i, ((v i : ℂ) * (Complex.I * (Ac (∑ j, p j ^ 2) : ℂ))) • γ i) =
      (Complex.I * (Ac (∑ j, p j ^ 2) : ℂ)) • cliffordSlash γ v := by
    simp only [cliffordSlash, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  have hcoeff : (∑ i, (v i : ℂ) * ((2 * p i * Ap (∑ j, p j ^ 2) : ℝ) : ℂ)) =
      ((2 * (∑ i, p i * v i) * Ap (∑ j, p j ^ 2) : ℝ) : ℂ) := by
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = (∑ i, ((v i : ℂ) * (Complex.I * (Ac (∑ j, p j ^ 2) : ℂ))) • γ i) +
        ∑ i, ((v i : ℂ) * ((2 * p i * Ap (∑ j, p j ^ 2) : ℝ) : ℂ)) •
          (Complex.I • cliffordSlash γ p + (m : ℂ) • (1 : A)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [radialSoftVertex, smul_add, smul_smul, smul_smul]
    _ = _ := by rw [hfirst, ← Finset.sum_smul, hcoeff]

section Norms
variable [DecidableEq ι] [StarRing A] [StarModule ℂ A] [CStarRing A] [NormOneClass A]

theorem radialSoftVertex_radial_norm_sq (γ : ι → A)
    (hγ : ∀ i, star (γ i) = γ i)
    (hClifford : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 : ℂ) • (1 : A) else 0)
    (Ac Ap : ℝ → ℝ) (m R : ℝ) (n : ι → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    ‖∑ i, (n i : ℂ) • radialSoftVertex γ Ac Ap m (fun j => R * n j) i‖ ^ 2 =
      (Ac (R ^ 2) + 2 * R ^ 2 * Ap (R ^ 2)) ^ 2 +
        4 * m ^ 2 * R ^ 2 * Ap (R ^ 2) ^ 2 := by
  have hG := clifford_unit_contraction γ hγ hClifford n hn
  have hq : ∑ i, (R * n i) ^ 2 = R ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum, hn, mul_one]
  have hnR : ∑ i, R * n i * n i = R := by
    simp only [mul_assoc, ← pow_two, ← Finset.mul_sum, hn, mul_one]
  have hs : cliffordSlash γ (fun i => R * n i) = (R : ℂ) • cliffordSlash γ n := by
    simp only [cliffordSlash, Complex.ofReal_mul, mul_smul, Finset.smul_sum]
  have he : (∑ i, (n i : ℂ) • radialSoftVertex γ Ac Ap m (fun j => R * n j) i) =
      wardRadialSymbol (cliffordSlash γ n) (Ac (R ^ 2) + 2 * R ^ 2 * Ap (R ^ 2))
        (2 * m * R * Ap (R ^ 2)) := by
    rw [radialSoftVertex_contraction, hq, hnR, hs]
    unfold wardRadialSymbol
    push_cast
    module
  rw [he, wardRadialSymbol_norm_sq (cliffordSlash γ n) hG.1 hG.2]
  ring

theorem radialSoftVertex_transverse_norm (γ : ι → A)
    (hγ : ∀ i, star (γ i) = γ i)
    (hClifford : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 : ℂ) • (1 : A) else 0)
    (Ac Ap : ℝ → ℝ) (m R : ℝ) (n v : ι → ℝ)
    (hn : ∑ i, n i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1)
    (hnv : ∑ i, n i * v i = 0) (hA : 0 ≤ Ac (R ^ 2)) :
    ‖∑ i, (v i : ℂ) • radialSoftVertex γ Ac Ap m (fun j => R * n j) i‖ = Ac (R ^ 2) := by
  have hG := clifford_unit_contraction γ hγ hClifford v hv
  have hq : ∑ i, (R * n i) ^ 2 = R ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum, hn, mul_one]
  have hnvR : ∑ i, R * n i * v i = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum, hnv, mul_zero]
  have he : (∑ i, (v i : ℂ) • radialSoftVertex γ Ac Ap m (fun j => R * n j) i) =
      wardRadialSymbol (cliffordSlash γ v) (Ac (R ^ 2)) 0 := by
    rw [radialSoftVertex_contraction, hq, hnvR]
    simp [wardRadialSymbol]
  rw [he]
  apply (sq_eq_sq₀ (norm_nonneg _) hA).mp
  simpa only [zero_pow two_ne_zero, add_zero] using wardRadialSymbol_norm_sq _ hG.1 hG.2 (Ac (R ^ 2)) 0

end Norms
end UV
