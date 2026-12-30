import UV.ContinueWilsonVisitInterval
import Mathlib.Analysis.Matrix.Order

/-! Endpoint and uniformly averaged visit of a real matrix Green kernel.
Use the ordered square-root factors even when the two precisions fail to
commute. Every calculation is on an arbitrary finite real mode space. -/
noncomputable section

open Matrix Real MeasureTheory
open scoped MatrixOrder

namespace UV.GroupoidVisit
set_option maxHeartbeats 1100000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K R : Matrix ι ι ℝ}
  (h : K.PosDef)

/-- Spectral action in the K basis. -/
def modes (f : ℝ → ℝ) : Matrix ι ι ℝ :=
  let U : Matrix ι ι ℝ := h.isHermitian.eigenvectorUnitary
  U * diagonal (fun i => f (h.isHermitian.eigenvalues i)) * Uᴴ

theorem modes_id : modes h id = K := by
  simpa [modes] using h.isHermitian.spectral_theorem.symm

theorem modes_one : modes h (fun _ => 1) = 1 := by
  unfold modes
  dsimp only
  rw [diagonal_one,mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp h.isHermitian.eigenvectorUnitary.2

theorem modes_mul (f g : ℝ → ℝ) :
    modes h f * modes h g = modes h (fun x => f x * g x) := by
  let U : Matrix ι ι ℝ := h.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp h.isHermitian.eigenvectorUnitary.2
  let D := fun f : ℝ → ℝ => diagonal fun i => f (h.isHermitian.eigenvalues i)
  change U * D f * Uᴴ * (U * D g * Uᴴ) = U * D (fun x => f x * g x) * Uᴴ
  rw [← mul_assoc, ← mul_assoc, mul_assoc (U * D f) Uᴴ, hU,mul_one, mul_assoc U]
  unfold D
  rw [diagonal_mul_diagonal]

theorem double_root : CFC.sqrt ((2:ℝ) • K) = modes h (fun x => √(2*x)) := by
  have hh : 0 ≤ modes h (fun x => √(2*x)) := by
    exact ((Matrix.PosSemidef.diagonal (fun i => Real.sqrt_nonneg
        (2 * h.isHermitian.eigenvalues i))).mul_mul_conjTranspose_same
        (h.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)).nonneg
  rw [CFC.sqrt_eq_iff _ _ (smul_nonneg (by norm_num) h.posSemidef.nonneg) hh]
  rw [modes_mul]
  conv_rhs => rw [← modes_id h]
  unfold modes
  dsimp only
  rw [← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  ext i j
  by_cases e : i = j
  · subst j
    simp only [Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul,id_eq,← sq]
    exact Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.eigenvalues_pos i).le)
  · simp [diagonal_apply_ne _ e]

/-- The unrescaled half-line covariance on the spectral fibres, before
forming U or taking the average. -/
def normal (r s : ℝ) := modes h (fun z => wilsonVisitGreen z r s)

def observed (R : Matrix ι ι ℝ) (r s : ℝ) : Matrix ι ι ℝ :=
  let L := CFC.sqrt R⁻¹ * CFC.sqrt ((2:ℝ) • K)
  L * normal h r s * Lᴴ

theorem observed_eq (R : Matrix ι ι ℝ) (r s : ℝ) :
    observed h R r s =
      CFC.sqrt R⁻¹ * modes h (fun z => exp (-z*|r-s|)) * CFC.sqrt R⁻¹ := by
  let A := CFC.sqrt R⁻¹
  let B := CFC.sqrt ((2:ℝ) • K)
  have he : B * normal h r s * B = modes h (fun z => exp (-z*|r-s|)) := by
    unfold B normal
    rw [double_root h,modes_mul,modes_mul]
    unfold modes
    dsimp only
    congr 2
    apply congrArg diagonal
    funext i
    have hz := h.eigenvalues_pos i
    rw [wilson_visit_green,mul_right_comm,← sq,Real.sq_sqrt (by positivity)]
    field_simp
  change A * B * normal h r s * (A * B)ᴴ = _
  have hA : Aᴴ = A := (CFC.sqrt_nonneg R⁻¹).posSemidef.isHermitian.eq
  have hB : Bᴴ = B := (CFC.sqrt_nonneg ((2:ℝ) • K)).posSemidef.isHermitian.eq
  rw [conjTranspose_mul,hA,hB,← mul_assoc,mul_assoc A B,mul_assoc A,he]

theorem endpoint (hR : R.PosDef) : observed h R 0 0 = R⁻¹ := by
  rw [observed_eq]
  simp only [sub_self,abs_zero,mul_zero,Real.exp_zero,modes_one,mul_one]
  exact CFC.sqrt_mul_sqrt_self _ hR.inv.posSemidef.nonneg

theorem modes_entry (A : Matrix ι ι ℝ) (f : ℝ → ℝ) (i j : ι) :
    let U : Matrix ι ι ℝ := h.isHermitian.eigenvectorUnitary
    (A * modes h f * A) i j = ∑ k,
      (A * U) i k * f (h.isHermitian.eigenvalues k) * (Uᴴ * A) k j := by
  let U : Matrix ι ι ℝ := h.isHermitian.eigenvectorUnitary
  let D := diagonal (fun k => f (h.isHermitian.eigenvalues k))
  change (A * (U * D * Uᴴ) * A) i j = _
  rw [← mul_assoc,← mul_assoc, mul_assoc (A * U * D), Matrix.mul_apply]
  simp only [D,U,Matrix.mul_diagonal]

theorem visit (R : Matrix ι ι ℝ) (a : ℝ) (i j : ι) :
    a⁻¹ ^ 2 * (∫ r in (0:ℝ)..a, ∫ s in (0:ℝ)..a, observed h R r s i j) =
      (CFC.sqrt R⁻¹ * modes h (wilsonVisitMultiplier a) * CFC.sqrt R⁻¹) i j := by
  let U : Matrix ι ι ℝ := h.isHermitian.eigenvectorUnitary
  let L := CFC.sqrt R⁻¹ * U
  let P := Uᴴ * CFC.sqrt R⁻¹
  let g (k : ι) (r s : ℝ) := L i k * exp (-h.isHermitian.eigenvalues k * |r-s|) * P k j
  have hc (k) : Continuous (Function.uncurry (g k)) := by unfold Function.uncurry g; fun_prop
  have hs (r : ℝ) (k : ι) : IntervalIntegrable (g k r) volume 0 a := by
    exact ((hc k).comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..
  have hr (k : ι) : IntervalIntegrable (fun r => ∫ s in (0:ℝ)..a, g k r s) volume 0 a := by
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := (volume : Measure ℝ)) (hc k) 0 a).intervalIntegrable ..
  simp_rw [observed_eq h,modes_entry]
  change a⁻¹ ^ 2 * (∫ r in (0:ℝ)..a, ∫ s in (0:ℝ)..a, ∑ k, g k r s) = _
  have inside (r : ℝ) : (∫ s in (0:ℝ)..a, ∑ k, g k r s) =
      ∑ k, ∫ s in (0:ℝ)..a, g k r s :=
    intervalIntegral.integral_finset_sum (fun k _ => hs r k)
  simp_rw [inside]
  rw [intervalIntegral.integral_finset_sum (fun k _ => hr k),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [g,wilsonVisitMultiplier,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  dsimp [L,P,U]
  ring

/-- The groupoid observation, including the law of the distance in the
uniform visit. No simultaneous diagonalization of K and R is used. -/
theorem covariance (hR : R.PosDef) {a : ℝ} (ha : 0 < a) :
    observed h R 0 0 = R⁻¹ ∧
    (∀ i j, a⁻¹ ^ 2 * (∫ r in (0:ℝ)..a, ∫ s in (0:ℝ)..a, observed h R r s i j) =
      (CFC.sqrt R⁻¹ * modes h (wilsonVisitMultiplier a) * CFC.sqrt R⁻¹) i j) ∧
    ∀ z, wilsonVisitMultiplier a z = ∫ t in (0:ℝ)..a, exp (-z*t)*(2/a)*(1-t/a) :=
  ⟨endpoint h hR,visit h R a,wilson_visit_triangle ha⟩

end UV.GroupoidVisit
