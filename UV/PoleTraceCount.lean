import UV.MatrixPencilCount
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Matrix

/-! The certified root count uses the trace of the actual matrix logarithmic
derivative on the circle. Its integer value counts multiplicities. -/

noncomputable section
open Matrix Set Metric Filter
open scoped Topology Complex
namespace UV.PoleMesh

variable {n : Type*} [Fintype n] [DecidableEq n]

private def detForm : ContinuousMultilinearMap ℂ (fun _ : n => n → ℂ) ℂ :=
  ⟨Matrix.detRowAlternating.toMultilinearMap,continuous_id.matrix_det⟩

theorem logDeriv_det (K : ℂ → Matrix n n ℂ) (V : Matrix n n ℂ) (z : ℂ)
    (hder : ∀ i j, HasDerivAt (fun t => K t i j) (V i j) z) (hdet : (K z).det ≠ 0) :
    logDeriv (fun t => (K t).det) z = ((K z)⁻¹*V).trace := by
  let A := K z
  let U := V*A⁻¹
  have hk : HasDerivAt (fun t i j => K t i j) (fun i j => V i j) z :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hder i))
  have h := (detForm.hasFDerivAt A).comp_hasDerivAt z hk
  have hdet' : deriv (fun t => (K t).det) z = ∑ i, (A.updateRow i (V i)).det := by
    exact h.deriv.trans (ContinuousMultilinearMap.linearDeriv_apply ..)
  have vi : U*A = V := by
    dsimp [U]; rw [Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),Matrix.mul_one]
  have row (i : n) : V i = ∑ j, (U i j) • A j := by
    funext l
    simpa only [mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      (congrArg (fun M : Matrix n n ℂ => M i l) vi).symm
  change deriv (fun t => (K t).det) z / A.det = _
  rw [hdet']
  simp_rw [row,det_updateRow_sum,smul_eq_mul]
  rw [←Finset.sum_mul,mul_div_cancel_right₀ _ hdet]
  exact Matrix.trace_mul_comm V A⁻¹

/-- The trace integral is exactly the integer divisor count, including
multiple zeros. Every matrix entry is holomorphic on a neighborhood of
the closed disk, and the boundary matrix is nonsingular. -/
theorem trace_circle_count (K : ℂ → Matrix n n ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun z => K z i j) (closedBall c r))
    (hn : ∀ z ∈ sphere c r, (K z).det ≠ 0) :
    (2*Real.pi*Complex.I:ℂ)⁻¹ * (∮ z in C(c,r),
      ((K z)⁻¹*(Matrix.of fun i j => deriv (fun t => K t i j) z)).trace)
       = (diskZeroCount (fun z => (K z).det) c r : ℂ) := by
  have hd : AnalyticOnNhd ℂ (fun z => (K z).det) (closedBall c r) := by
    intro z hz
    exact matrix_det_analyticAt (analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mpr (fun j => h i j z hz)))
  rw [←disk_argument_principle hd hr hn]
  congr 1
  apply circleIntegral.integral_congr hr.le
  intro z hz
  apply Eq.symm
  exact logDeriv_det K _ z (fun i j => ((h i j z (sphere_subset_closedBall hz)).differentiableAt.hasDerivAt)) (hn z hz)

/-- A certified complex quadrature near one isolates the actual integer
count. The input error includes the quadrature and its arithmetic. -/
theorem quadrature_count_one (N : ℤ) (Q : ℂ) (ε : ℝ) (herr : ‖Q-(N:ℂ)‖ ≤ ε)
    (hclose : ‖Q-1‖+ε < 1/2) : N = 1 := by
  have ht := dist_triangle (N:ℂ) Q 1
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev (N:ℂ) Q] at ht
  have hlt : ‖(N:ℂ)-1‖ < 1 := by linarith
  have eq : (N:ℂ)-1 = ((N-1:ℤ):ℂ) := by push_cast; rfl
  rw [eq,Complex.norm_intCast] at hlt
  have ha : |N-1| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at ha
  omega

/-- The certified quadrature yields the location multiplicity assertion
for the original pencil, without a separate count-one hypothesis. -/
theorem quadrature_unique_simple (K : ℂ → Matrix n n ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun z => K z i j) (closedBall c r))
    (hn : ∀ z ∈ sphere c r, (K z).det ≠ 0) (Q : ℂ) (ε : ℝ)
    (herr : ‖Q-(2*Real.pi*Complex.I:ℂ)⁻¹ *
      (∮ z in C(c,r), ((K z)⁻¹*(Matrix.of fun i j => deriv (fun t => K t i j) z)).trace)‖ ≤ ε)
    (close : ‖Q-1‖+ε < 1/2) :
    ∃ z ∈ ball c r, (K z).det = 0 ∧ deriv (fun t => (K t).det) z ≠ 0 ∧
      ∀ w ∈ ball c r, (K w).det = 0 → w = z := by
  rw [trace_circle_count K c hr h hn] at herr
  apply disk_zeroCount_one_unique_simple _ hr hn (quadrature_count_one _ Q ε herr close)
  intro z hz
  exact matrix_det_analyticAt (analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mpr (fun j => h i j z hz)))

/-- The manuscript's entire polynomial can have excellent values at
every mesh node while vanishing on the intervening arc. -/
theorem sampling_counterexample (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    let f := fun z : ℂ => 1+(z/(R:ℂ))^n
    (∀ j : ℤ, f (circleMap 0 R (2*Real.pi*j/n)) = 2) ∧
      f (circleMap 0 R (Real.pi/n)) = 0 := by
  intro f
  have hRc : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have form (θ : ℝ) : f (circleMap 0 R θ) = 1+Complex.exp ((n:ℂ)*((θ:ℂ)*Complex.I)) := by
    simp [f,circleMap,hRc,Complex.exp_nat_mul]
  constructor
  · intro j
    rw [form]
    push_cast
    rw [show (n:ℂ)*((2*(Real.pi:ℂ)*j/n)*Complex.I) = j*(2*(Real.pi:ℂ)*Complex.I) by field_simp]
    rw [Complex.exp_int_mul_two_pi_mul_I]
    norm_num
  · rw [form]
    push_cast
    rw [show (n:ℂ)*(((Real.pi:ℂ)/n)*Complex.I) = (Real.pi:ℂ)*Complex.I by field_simp,Complex.exp_pi_mul_I]
    ring

end UV.PoleMesh
