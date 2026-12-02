import UV.MatrixNullVectors
import UV.MatrixJacobi
import UV.MatrixPole
import UV.JordanResidueAnalytic
import UV.PoleFamily
import UV.GraphDomainResponse

/-! Exact null-vector formulas for actual matrix inverse residues and
actual derivatives of affine-pencil root branches. The rank-one property
and its normalization are conclusions. The local root derivative theorem
uses an actual differentiable branch satisfying the determinant equation,
not a separately defined perturbation functional. -/

noncomputable section
open Set Filter Metric Complex Matrix
open scoped Topology Matrix.Norms.Elementwise

namespace UV

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The source's normalized left/right null-vector residue for the genuine
matrix inverse at an algebraically simple determinant zero. -/
theorem matrix_inverse_null_residue {K : ℂ → Matrix n n ℂ} {p : ℂ}
    (hK : AnalyticAt ℂ K p) (hzero : (K p).det = 0)
    (hsimple : deriv (fun z => (K z).det) p ≠ 0)
    {v w : n → ℂ} (hv : K p *ᵥ v = 0) (hw : w ᵥ* K p = 0)
    (hd : w ⬝ᵥ (deriv K p *ᵥ v) ≠ 0) :
    simplePoleResidue (fun z => (K z)⁻¹) p =
      (w ⬝ᵥ (deriv K p *ᵥ v))⁻¹ • Matrix.vecMulVec v w := by
  obtain ⟨_, _, _, _, hres⟩ := matrix_inverse_simple_pole hK hzero
    (matrix_det_analyticAt hK).differentiableAt.hasDerivAt hsimple
  rw [hres, determinant_deriv hK.differentiableAt]
  exact (matrix_adjugate_normalized_nullvectors hzero
    (simple_determinant_adjugate_ne_zero hK.differentiableAt hsimple) hv hw hd).2

/-- The literal holomorphic input/output observable has the normalized
outer-product residue, with its actual projected endpoint vectors. -/
theorem matrix_observable_null_residue {i o : Type*} [Fintype i] [Fintype o]
    {K : ℂ → Matrix n n ℂ} {Lout : ℂ → Matrix o n ℂ} {Lin : ℂ → Matrix n i ℂ}
    {p : ℂ} (hK : AnalyticAt ℂ K p) (hLout : AnalyticAt ℂ Lout p)
    (hLin : AnalyticAt ℂ Lin p) (hzero : (K p).det = 0)
    (hsimple : deriv (fun z => (K z).det) p ≠ 0)
    {v w : n → ℂ} (hv : K p *ᵥ v = 0) (hw : w ᵥ* K p = 0)
    (hd : w ⬝ᵥ (deriv K p *ᵥ v) ≠ 0) :
    simplePoleResidue (matrixInverseObservable K Lout Lin) p =
      (w ⬝ᵥ (deriv K p *ᵥ v))⁻¹ •
        Matrix.vecMulVec (Lout p *ᵥ v) (w ᵥ* Lin p) := by
  obtain ⟨_, _, _, _, hres, _⟩ := matrix_observable_simple_pole hK hLout hLin hzero
    (matrix_det_analyticAt hK).differentiableAt.hasDerivAt hsimple
  have hn := (matrix_adjugate_normalized_nullvectors hzero
    (simple_determinant_adjugate_ne_zero hK.differentiableAt hsimple) hv hw hd).2
  rw [← determinant_deriv hK.differentiableAt] at hn
  rw [hres, ← Matrix.smul_mul, ← Matrix.mul_smul, hn,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

/-- The full local resolvent is the normalized rank-one pole plus an
actual holomorphic regular part; the latter is a constructed divided
difference of the analytic pole numerator. -/
theorem matrix_inverse_null_resolvent {K : ℂ → Matrix n n ℂ} {p : ℂ}
    (hK : AnalyticAt ℂ K p) (hzero : (K p).det = 0)
    (hsimple : deriv (fun z => (K z).det) p ≠ 0)
    {v w : n → ℂ} (hv : K p *ᵥ v = 0) (hw : w ᵥ* K p = 0)
    (hd : w ⬝ᵥ (deriv K p *ᵥ v) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ H : ℂ → Matrix n n ℂ,
      AnalyticOnNhd ℂ H (ball p r) ∧
      ∀ z ∈ ball p r, z ≠ p →
        (K z)⁻¹ = (z - p)⁻¹ •
          ((w ⬝ᵥ (deriv K p *ᵥ v))⁻¹ • Matrix.vecMulVec v w) + H z := by
  let k := fun z => (K z).det
  let a := fun z => (K z).adjugate
  obtain ⟨r, hr, hk, ha, honly, _, _, _⟩ := local_simple_denominator_pole
    (matrix_det_analyticAt hK) (matrix_adjugate_analyticAt hK) hzero
    (matrix_det_analyticAt hK).differentiableAt.hasDerivAt hsimple
  have hka : AnalyticOnNhd ℂ k (ball p r) :=
    (hk.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have haa : AnalyticOnNhd ℂ a (ball p r) :=
    (ha.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  let G : ℂ → Matrix n n ℂ := fun z => (dslope k p z)⁻¹ • a z
  have hdata := analytic_simple_denominator_regular_part (mem_ball_self hr) hka haa
    hzero hsimple (fun z hz hzp => honly z (ball_subset_closedBall hz) hzp)
  have hGp : G p = (w ⬝ᵥ (deriv K p *ᵥ v))⁻¹ • Matrix.vecMulVec v w := by
    dsimp only [G]
    rw [dslope_same, determinant_deriv hK.differentiableAt]
    exact (matrix_adjugate_normalized_nullvectors hzero
      (simple_determinant_adjugate_ne_zero hK.differentiableAt hsimple) hv hw hd).2
  refine ⟨r, hr, dslope G p, hdata.2.1, fun z hz hzp => ?_⟩
  rw [matrix_inverse_adjugate_quotient, hdata.2.2.1 z hz hzp, ← hGp,
    dslope_of_ne G hzp]
  simp only [slope, vsub_eq_sub, smul_sub]
  abel

/-- Differentiate the determinant equation of an actual affine-pencil
root branch. The result is exactly the source null-vector quotient. -/
theorem affine_pencil_root_null_derivative
    {K D : ℂ → Matrix n n ℂ} {z : ℂ → ℂ} {p z' : ℂ}
    (hK : DifferentiableAt ℂ K p) (hD : DifferentiableAt ℂ D p)
    (hz : HasDerivAt z z' 0) (hz0 : z 0 = p)
    (hroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (z l) + l • D (z l)).det = 0)
    (hzero : (K p).det = 0) (hsimple : deriv (fun q => (K q).det) p ≠ 0)
    {v w : n → ℂ} (hv : K p *ᵥ v = 0) (hw : w ᵥ* K p = 0)
    (hd : w ⬝ᵥ (deriv K p *ᵥ v) ≠ 0) :
    z' = -(w ⬝ᵥ (D p *ᵥ v)) / (w ⬝ᵥ (deriv K p *ᵥ v)) := by
  have hkz : HasDerivAt (fun l => K (z l)) (z' • deriv K p) 0 := by
    have hh := hK.hasDerivAt.scomp_of_eq 0 hz hz0.symm
    exact hh
  have hdz : HasDerivAt (fun l => D (z l)) (z' • deriv D p) 0 := by
    exact hD.hasDerivAt.scomp_of_eq 0 hz hz0.symm
  have hA : HasDerivAt (fun l : ℂ => K (z l) + l • D (z l))
      (z' • deriv K p + D p) 0 := by
    simpa only [hz0, id_eq, one_smul, zero_smul, add_zero, zero_add] using
      hkz.add ((hasDerivAt_id (0 : ℂ)).smul hdz)
  have hJ := determinant_hasDerivAt hA
  have hconst : HasDerivAt (fun l : ℂ => (K (z l) + l • D (z l)).det) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hroot
  have heq := hJ.unique hconst
  simp only [hz0, zero_smul, add_zero, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at heq
  have hvne : v ≠ 0 := by intro h; apply hd; simp [h]
  have hwne : w ≠ 0 := by intro h; apply hd; simp [h]
  obtain ⟨c, hc, hfac⟩ := matrix_adjugate_null_factorization hzero
    (simple_determinant_adjugate_ne_zero hK hsimple) hv hw hvne hwne
  rw [hfac, Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_mul,
    Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_mul] at heq
  simp only [smul_eq_mul] at heq
  have hmul : c * (z' * (w ⬝ᵥ (deriv K p *ᵥ v)) + w ⬝ᵥ (D p *ᵥ v)) = 0 := by
    linear_combination heq
  have hsum := (mul_eq_zero.mp hmul).resolve_left hc
  apply (eq_div_iff hd).mpr
  linear_combination hsum

/-- The derivative formula holds for the actual root constructed from the
certified contour moment. The norm in the margin is its Euclidean operator
norm, written through the canonical matrix-to-operator equivalence. -/
theorem matrixPoleRoot_null_derivative {K D : ℂ → Matrix n n ℂ}
    {p : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hK : ∀ i j, AnalyticOnNhd ℂ (fun z => K z i j) (closedBall p r))
    (hD : ∀ i j, AnalyticOnNhd ℂ (fun z => D z i j) (closedBall p r))
    (hb : ∀ z ∈ sphere p r, (K z).det ≠ 0)
    (hzero : (K p).det = 0) (hsimple : deriv (fun z => (K z).det) p ≠ 0)
    (honly : ∀ z ∈ ball p r, (K z).det = 0 → z = p)
    (hmargin : ∀ z ∈ sphere p r,
      ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (Ring.inverse (K z) * D z)‖ ≤ θ)
    {v w : n → ℂ} (hv : K p *ᵥ v = 0) (hw : w ᵥ* K p = 0)
    (hd : w ⬝ᵥ (deriv K p *ᵥ v) ≠ 0) :
    deriv (matrixPoleRoot K D p r) 0 =
      -(w ⬝ᵥ (D p *ᵥ v)) / (w ⬝ᵥ (deriv K p *ᵥ v)) := by
  obtain ⟨ha, hinit, hroot⟩ := matrix_pole_holomorphic_family hr hθ hK hD hb
    hzero hsimple honly hmargin
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) θ⁻¹ := mem_ball_self (inv_pos.mpr hθ)
  have hKp : AnalyticAt ℂ K p := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
    hK i j p (mem_closedBall_self hr.le)
  have hDp : AnalyticAt ℂ D p := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
    hD i j p (mem_closedBall_self hr.le)
  apply affine_pencil_root_null_derivative hKp.differentiableAt hDp.differentiableAt
    (ha 0 h0).differentiableAt.hasDerivAt hinit _ hzero hsimple hv hw hd
  filter_upwards [ball_mem_nhds (0 : ℂ) (inv_pos.mpr hθ)] with l hl
  exact (hroot l hl).2.1

/-- Coordinates of an actual continuous left functional in the Euclidean
standard basis. They describe a represented adjoint row when that is the
chosen physical functional. -/
def matrixNullRow (W : EuclideanSpace ℂ n →L[ℂ] ℂ) : n → ℂ :=
  fun i => W (WithLp.toLp 2 (Pi.single i 1))

theorem matrixNullRow_eval (W : EuclideanSpace ℂ n →L[ℂ] ℂ) (x : n → ℂ) :
    W (WithLp.toLp 2 x) = matrixNullRow W ⬝ᵥ x := by
  have hx : (WithLp.toLp 2 x : EuclideanSpace ℂ n) =
      ∑ j : n, x j • (WithLp.toLp 2 (Pi.single j 1) : EuclideanSpace ℂ n) := by
    simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply, PiLp.toLp_apply] using
      ((PiLp.basisFun 2 ℂ n).sum_repr (WithLp.toLp 2 x)).symm
  rw [hx, map_sum]
  simp only [map_smul, matrixNullRow, dotProduct, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matrixNullRow_matrix (W : EuclideanSpace ℂ n →L[ℂ] ℂ)
    (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A v) =
      matrixNullRow W ⬝ᵥ (A *ᵥ WithLp.ofLp v) := by
  change W (WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)) = _
  exact matrixNullRow_eval W _

/-- The actual root derivative equals precisely the continuous-linear
functional used in the Schur error bound, with the same operator norm. -/
theorem affine_pencil_root_response_derivative
    {K D : ℂ → Matrix n n ℂ} {z : ℂ → ℂ} {p z' : ℂ}
    (hK : DifferentiableAt ℂ K p) (hD : DifferentiableAt ℂ D p)
    (hz : HasDerivAt z z' 0) (hz0 : z 0 = p)
    (hroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (z l) + l • D (z l)).det = 0)
    (hzero : (K p).det = 0) (hsimple : deriv (fun q => (K q).det) p ≠ 0)
    (W : EuclideanSpace ℂ n →L[ℂ] ℂ) (v : EuclideanSpace ℂ n)
    (hv : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (K p) v = 0)
    (hW : ∀ x, W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (K p) x) = 0)
    (hd : W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (deriv K p) v) ≠ 0) :
    z' = responsePoleDerivative W v
      (W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (deriv K p) v))
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (D p)) := by
  have hvr : K p *ᵥ WithLp.ofLp v = 0 := by
    simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using congrArg WithLp.ofLp hv
  have hwr : matrixNullRow W ᵥ* K p = 0 := by
    funext j
    have hj := hW (WithLp.toLp 2 (Pi.single j 1))
    rw [Matrix.toEuclideanCLM_toLp, matrixNullRow_eval, Matrix.mulVec_single_one] at hj
    exact hj
  rw [matrixNullRow_matrix] at hd
  have he := affine_pencil_root_null_derivative hK hD hz hz0 hroot hzero hsimple hvr hwr hd
  simpa only [responsePoleDerivative, matrixNullRow_matrix] using he

/-- Quantitative comparison of the actual first derivatives of two
represented root branches, in the same compatible operator norm. -/
theorem affine_pencil_actual_rate_error
    {K DX DY : ℂ → Matrix n n ℂ} {zX zY : ℂ → ℂ} {p x' y' : ℂ}
    (hK : DifferentiableAt ℂ K p) (hDX : DifferentiableAt ℂ DX p)
    (hDY : DifferentiableAt ℂ DY p)
    (hzX : HasDerivAt zX x' 0) (hzY : HasDerivAt zY y' 0)
    (hX0 : zX 0 = p) (hY0 : zY 0 = p)
    (hXroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (zX l) + l • DX (zX l)).det = 0)
    (hYroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (zY l) + l • DY (zY l)).det = 0)
    (hzero : (K p).det = 0) (hsimple : deriv (fun q => (K q).det) p ≠ 0)
    (W : EuclideanSpace ℂ n →L[ℂ] ℂ) (v : EuclideanSpace ℂ n)
    (hv : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (K p) v = 0)
    (hW : ∀ x, W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (K p) x) = 0)
    (hd : W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (deriv K p) v) ≠ 0) :
    |(-2 * x'.im) - (-2 * y'.im)| ≤
      2 * (‖W‖ * ‖v‖ /
        ‖W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (deriv K p) v)‖) *
      ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (DX p) -
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (DY p)‖ := by
  have hx := affine_pencil_root_response_derivative hK hDX hzX hX0 hXroot
    hzero hsimple W v hv hW hd
  have hy := affine_pencil_root_response_derivative hK hDY hzY hY0 hYroot
    hzero hsimple W v hv hW hd
  rw [hx, hy]
  exact response_pole_rate_error W v hd _ _

/-- The full a posteriori graph-domain Schur certificate with actual
finite-pencil first-order rates. The two displayed matrix identifications
are the source's exact Schur corrections at the shared baseline point. -/
theorem graph_domain_actual_pole_rate_error
    {Dom H : Type*} [NormedAddCommGroup Dom] [NormedSpace ℂ Dom] [CompleteSpace Dom]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : Dom →L[ℂ] H) (RY : H ≃L[ℂ] Dom)
    (hA : A = RY.symm.toContinuousLinearMap) (δ : Dom →L[ℂ] H)
    {B ε : ℝ} (hB : ‖RY.toContinuousLinearMap‖ ≤ B) (hε : ‖δ‖ ≤ ε)
    (hq : B * ε < 1) (D0 : H →L[ℂ] Dom)
    (U : Dom →L[ℂ] EuclideanSpace ℂ n) (V : EuclideanSpace ℂ n →L[ℂ] H)
    {K DX DY : ℂ → Matrix n n ℂ} {zX zY : ℂ → ℂ} {p x' y' : ℂ}
    (hDX0 : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (DX p) =
      -U.comp (((A - δ).inverse - D0).comp V))
    (hDY0 : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (DY p) =
      -U.comp ((RY.toContinuousLinearMap - D0).comp V))
    (hK : DifferentiableAt ℂ K p) (hDX : DifferentiableAt ℂ DX p)
    (hDY : DifferentiableAt ℂ DY p)
    (hzX : HasDerivAt zX x' 0) (hzY : HasDerivAt zY y' 0)
    (hX0 : zX 0 = p) (hY0 : zY 0 = p)
    (hXroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (zX l) + l • DX (zX l)).det = 0)
    (hYroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (zY l) + l • DY (zY l)).det = 0)
    (hzero : (K p).det = 0) (hsimple : deriv (fun q => (K q).det) p ≠ 0)
    (W : EuclideanSpace ℂ n →L[ℂ] ℂ) (v : EuclideanSpace ℂ n)
    (hv : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (K p) v = 0)
    (hW : ∀ x, W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (K p) x) = 0)
    (hd : W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (deriv K p) v) ≠ 0) :
    (A - δ).IsInvertible ∧ ‖(A - δ).inverse‖ ≤ B / (1 - B * ε) ∧
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (DX p) -
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (DY p)‖ ≤
      ‖U‖ * ‖V‖ * B ^ 2 * ε / (1 - B * ε) ∧
    |(-2 * x'.im) - (-2 * y'.im)| ≤
      2 * (‖W‖ * ‖v‖ /
        ‖W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (deriv K p) v)‖) *
        (‖U‖ * ‖V‖ * B ^ 2 * ε / (1 - B * ε)) := by
  have hx := affine_pencil_root_response_derivative hK hDX hzX hX0 hXroot
    hzero hsimple W v hv hW hd
  have hy := affine_pencil_root_response_derivative hK hDY hzY hY0 hYroot
    hzero hsimple W v hv hW hd
  have hs := graph_domain_aposteriori_schur_rate A RY hA δ hB hε hq D0 U V W v
    (W ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (deriv K p) v)) hd
  rw [← hDX0, ← hDY0] at hs
  rw [hx, hy]
  exact hs

end UV
