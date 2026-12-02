import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! The finite-node contour certificate of `eq:OQED-mesh-contour-margin`.
The norm is the actual Euclidean operator norm. The least singular value
is its variational unit-sphere minimum; the between-node estimate is
derived from the complex derivative along the circle, rather than assumed.
-/

noncomputable section
open Set Metric Complex
open scoped Topology Matrix.Norms.L2Operator

namespace UV

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The variational smallest singular value of an actual complex matrix. -/
def contourSmallestSingularValue (A : Matrix n n ℂ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℂ n => ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A x‖) '' sphere 0 1)

theorem contourSmallestSingularValue_attained (A : Matrix n n ℂ) :
    ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      contourSmallestSingularValue A = ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A x‖ := by
  have hc : Continuous (fun x : EuclideanSpace ℂ n => ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A x‖) :=
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A).continuous.norm
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  refine ⟨x, by simpa using hx, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨0, fun _ ⟨y, _, hy⟩ => hy ▸ norm_nonneg _⟩ ⟨x, hx, rfl⟩
  · exact le_csInf ⟨_, x, hx, rfl⟩ (fun _ ⟨y, hy, heq⟩ => heq ▸ hmin hy)

theorem contourSmallestSingularValue_nonneg (A : Matrix n n ℂ) :
    0 ≤ contourSmallestSingularValue A := by
  obtain ⟨x, _, hx⟩ := contourSmallestSingularValue_attained A
  rw [hx]
  exact norm_nonneg _

omit [Nonempty n] in
theorem contourSmallestSingularValue_lower (A : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    contourSmallestSingularValue A * ‖x‖ ≤ ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℂ n := (‖x‖⁻¹ : ℂ) • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnx.ne']
  have hs : contourSmallestSingularValue A ≤ ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A u‖ :=
    csInf_le ⟨0, fun _ ⟨y, _, hy⟩ => hy ▸ norm_nonneg _⟩
      ⟨u, by simpa using hu, rfl⟩
  have hm := mul_le_mul_of_nonneg_right hs hnx.le
  simpa [u, map_smul, norm_smul, mul_assoc, mul_left_comm, mul_comm, hnx.ne'] using hm

/-- The least singular value has the same Lipschitz constant as the
matrix in the spectral norm. -/
theorem contourSmallestSingularValue_sub_le (A B : Matrix n n ℂ) :
    contourSmallestSingularValue A - contourSmallestSingularValue B ≤ ‖A - B‖ := by
  obtain ⟨x, hx, hB⟩ := contourSmallestSingularValue_attained B
  have hA := contourSmallestSingularValue_lower A x
  rw [hx, mul_one] at hA
  have hn := ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A - B)).le_opNorm x
  rw [hx, mul_one, ← Matrix.cstar_norm_def] at hn
  have he : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A x =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A - B) x + (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) B x := by
    simp
  have ht := norm_add_le ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A - B) x) ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) B x)
  rw [← he, ← hB] at ht
  linarith

theorem contourSmallestSingularValue_lipschitz (A B : Matrix n n ℂ) :
    |contourSmallestSingularValue A - contourSmallestSingularValue B| ≤ ‖A - B‖ := by
  exact abs_le.mpr ⟨by
    have h := contourSmallestSingularValue_sub_le B A
    rw [norm_sub_rev] at h
    linarith, contourSmallestSingularValue_sub_le A B⟩

omit [Nonempty n] in
/-- A positive certified lower bound proves actual matrix invertibility
and the reciprocal inverse-norm estimate. -/
theorem contour_inverse_bound_of_singularValue {A : Matrix n n ℂ} {d : ℝ}
    (hd : 0 < d) (hA : d ≤ contourSmallestSingularValue A) :
    A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ d⁻¹ := by
  have hlower (x : EuclideanSpace ℂ n) : d * ‖x‖ ≤ ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A x‖ :=
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans
      (contourSmallestSingularValue_lower A x)
  have hinj : Function.Injective ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A) := by
    intro x y hxy
    have hh := hlower (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at hh
    have hn : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hraw : Function.Injective A.mulVec := by
    intro x y hxy
    have hh : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A (WithLp.toLp 2 x) =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A (WithLp.toLp 2 y) := by
      simpa only [Matrix.toEuclideanCLM_toLp] using congrArg (WithLp.toLp 2) hxy
    exact congrArg WithLp.ofLp (hinj hh)
  have hunit := Matrix.mulVec_injective_iff_isUnit.mp hraw
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  refine ⟨isUnit_iff_ne_zero.mp hdet, ?_⟩
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hd.le)
  intro x
  have hh := hlower ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A⁻¹ x)
  have he : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A⁻¹ x) = x := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, Matrix.mul_nonsing_inv A hdet]
    simp
  rw [he] at hh
  exact (le_div_iff₀ hd).mpr (by simpa [mul_comm] using hh) |>.trans_eq (by ring)

/-- Complex derivative control on the circle gives the actual arc estimate.
The angular parameters may be arbitrary real lifts, so arcs crossing the
usual zero-angle cut are included. -/
theorem circle_derivative_arc_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {K : ℂ → E} {c : ℂ} {r L : ℝ} (hr : 0 ≤ r)
    (hK : ∀ z ∈ sphere c r, DifferentiableAt ℂ K z)
    (hL : ∀ z ∈ sphere c r, ‖deriv K z‖ ≤ L) (θ φ : ℝ) :
    ‖K (circleMap c r θ) - K (circleMap c r φ)‖ ≤ L * (r * |θ - φ|) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => K (circleMap c r s))
      ((circleMap 0 r t * I) • deriv K (circleMap c r t)) t :=
    (hK _ (circleMap_mem_sphere c hr t)).hasDerivAt.scomp t (hasDerivAt_circleMap c r t)
  have hb (t : ℝ) : ‖deriv (fun s : ℝ => K (circleMap c r s)) t‖ ≤ L * r := by
    rw [(hd t).deriv, norm_smul, norm_mul, norm_circleMap_zero, norm_I,
      mul_one, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (hL _ (circleMap_mem_sphere c hr t)) hr).trans_eq
      (mul_comm r L)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ : t ∈ (univ : Set ℝ)) => (hd t).differentiableAt)
    (fun t (_ : t ∈ (univ : Set ℝ)) => hb t)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ φ) (mem_univ θ)
  simpa only [Real.norm_eq_abs, mul_assoc] using hh

/-- A finite set of certified node values gives a bound on the whole
circle, including all points between samples. The covering premise is
precisely that a node is reachable by an arc of length at most h. -/
theorem finite_node_contour_margin {ι : Type*} [Fintype ι] [Nonempty ι]
    {KY KX : ℂ → Matrix n n ℂ} {c : ℂ} {r L h ε : ℝ}
    (α : ι → ℝ) (σ : ι → ℝ) (hr : 0 < r) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hKY : ∀ z ∈ sphere c r, DifferentiableAt ℂ KY z)
    (hderiv : ∀ z ∈ sphere c r, ‖deriv KY z‖ ≤ L)
    (hnodes : ∀ j, σ j ≤ contourSmallestSingularValue (KY (circleMap c r (α j))))
    (hcover : ∀ θ : ℝ, ∃ j : ι, ∃ φ : ℝ,
      circleMap c r φ = circleMap c r (α j) ∧ r * |θ - φ| ≤ h)
    (herror : ∀ z ∈ sphere c r, ‖KX z - KY z‖ ≤ ε)
    (hmargin : ε < Finset.univ.inf' Finset.univ_nonempty σ - L * h) :
    let d := Finset.univ.inf' Finset.univ_nonempty σ - L * h
    ∀ z ∈ sphere c r,
      d ≤ contourSmallestSingularValue (KY z) ∧ (KY z).det ≠ 0 ∧
      ‖(KY z)⁻¹‖ ≤ d⁻¹ ∧ ‖(KY z)⁻¹‖ * ‖KX z - KY z‖ ≤ ε / d ∧ ε / d < 1 := by
  dsimp only
  let d := Finset.univ.inf' Finset.univ_nonempty σ - L * h
  have hd : 0 < d := lt_of_le_of_lt hε hmargin
  intro z hz
  have hzrange : z ∈ range (circleMap c r) := by
    rw [range_circleMap, abs_of_pos hr]
    exact hz
  obtain ⟨θ, rfl⟩ := hzrange
  obtain ⟨j, φ, hφ, hdist⟩ := hcover θ
  have hdiff := circle_derivative_arc_bound hr.le hKY hderiv θ φ
  rw [hφ] at hdiff
  have hdiff' : ‖KY (circleMap c r θ) - KY (circleMap c r (α j))‖ ≤ L * h :=
    hdiff.trans (mul_le_mul_of_nonneg_left hdist hL)
  have hlip := contourSmallestSingularValue_sub_le
    (KY (circleMap c r (α j))) (KY (circleMap c r θ))
  rw [norm_sub_rev] at hlip
  have hmin : Finset.univ.inf' Finset.univ_nonempty σ ≤ σ j :=
    Finset.inf'_le σ (Finset.mem_univ j)
  have hlow : d ≤ contourSmallestSingularValue (KY (circleMap c r θ)) := by
    dsimp only [d]
    linarith [hnodes j]
  obtain ⟨hdet, hinv⟩ := contour_inverse_bound_of_singularValue hd hlow
  refine ⟨hlow, hdet, hinv, ?_, (div_lt_one hd).mpr hmargin⟩
  exact (mul_le_mul hinv (herror _ hz) (norm_nonneg _) (inv_nonneg.mpr hd.le)).trans_eq
    (by ring)

end UV
