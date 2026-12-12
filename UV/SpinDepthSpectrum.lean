import UV.SpinDepth
import UV.CTDepthIntegral

/-! Explicit dispersion, operator-norm bound and electric slope in the
reference charged spinor realization on the sector plane. -/
noncomputable section
open Matrix Real MeasureTheory
open scoped Matrix.Norms.L2Operator SchwartzMap

namespace UV.SectorPlane

variable (S : SpinClifford) (v : ℝ) {κ r : ℝ} (hκ : 0<κ) (hr : 0<r)

theorem spin_norm_square (m : ℝ) (k : Spatial) :
    let H := ((spinHopping S v hκ hr).data k).hamiltonian m
    ‖H‖^2 = m^2+v^2*‖k‖^2*exp (-2*κ*r*‖k‖^2) := by
  intro H
  let e := m^2+v^2*‖k‖^2*exp (-2*κ*r*‖k‖^2)
  have he : 0≤e := by unfold e; positivity
  have sq : H*H=(e:ℂ) • (1:DiracMatrix) := spin_dispersion S v hκ hr m k
  have hstar : star H=H := (((spinHopping S v hκ hr).data k).hamiltonian_hermitian m).eq
  rw [pow_two,←CStarRing.norm_star_mul_self,hstar,sq,norm_smul,norm_one,mul_one,
    Complex.norm_real,Real.norm_of_nonneg he]

/-- The physical mass bounds the dispersion from below, uniformly
in the finite real velocity and the depth. The only ultraviolet
cost of the unmarked Hamiltonian supremum is one inverse width. -/
theorem spin_gap_bound {m : ℝ} (hm : 0<m) (k : Spatial) :
    let H := ((spinHopping S v hκ hr).data k).hamiltonian m
    m ≤ ‖H‖ ∧ ‖H‖ ≤ m + |v| / sqrt (κ*r) := by
  intro H
  have h := spin_norm_square S v hκ hr m k
  let z := κ*r*‖k‖^2
  have z0 : 0≤z := by dsimp [z]; positivity
  have h1 : z≤exp (2*z) := (by linarith only [z0] : z≤2*z+1).trans (add_one_le_exp _)
  have h2 : ‖k‖^2 * exp (-2*κ*r*‖k‖^2) ≤ (κ*r)⁻¹ := by
    rw [show -2*κ*r*‖k‖^2=-(2*z) by unfold z; ring,exp_neg,←div_eq_mul_inv,
      div_le_iff₀ (exp_pos _),←div_eq_inv_mul,le_div_iff₀ (mul_pos hκ hr),mul_comm]
    exact h1
  have h3 : v^2*‖k‖^2*exp (-2*κ*r*‖k‖^2) ≤ (|v|/sqrt (κ*r))^2 := by
    rw [mul_assoc,div_pow,sq_abs,sq_sqrt (mul_pos hκ hr).le,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [h]
    exact le_add_of_nonneg_right (by positivity)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [h]
    nlinarith only [h3,mul_nonneg hm.le (by positivity : 0≤|v|/sqrt (κ*r))]

theorem spin_origin_derivative :
    fderiv ℝ (spinSymbol S v hκ hr) 0 = v • S.slash := by
  let F := fun k : Spatial => v*exp (-(κ*r*‖k‖^2))
  have hf : Differentiable ℝ F :=
    (differentiable_const v).mul ((differentiable_const (κ*r)).mul (differentiable_id.norm_sq ℝ)).neg.exp
  have he : ⇑(spinSymbol S v hκ hr) = F • ⇑S.slash :=
    funext (spin_symbol_apply S v hκ hr)
  rw [he,((hf 0).hasFDerivAt.smul S.slash.hasFDerivAt).fderiv]
  simp [F]
  ext k
  simp

/-- A uniform electric connection translates the spatial symbol. Its
first variation at zero momentum along coordinate i is q v αᵢ. -/
theorem spin_electric_slope (q : ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => spinSymbol S v hκ hr (t • (q • EuclideanSpace.single i (1:ℝ))))
      ((q*v) • S.α i) 0 := by
  let e : Spatial := EuclideanSpace.single i (1:ℝ)
  have eq : S.slash e=S.α i := by
    rw [SpinClifford.slash_apply,Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e,hj]
    · simp
  have line : HasDerivAt (fun t : ℝ => t • (q • e)) (q • e) 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const (q • e)
  have ht := (spinSymbol S v hκ hr).differentiableAt.hasFDerivAt.comp_hasDerivAt (0:ℝ) line
  rw [zero_smul,spin_origin_derivative] at ht
  simpa only [Function.comp_def,ContinuousLinearMap.smul_apply,map_smul,eq,smul_smul,
    mul_comm v q] using ht

/-- No upper limit on the depth is needed for an individual torus.
The external endpoints use the same measured Wilson source as the loops. -/
theorem spin_fixed_positive_depth {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [DecidableEq K] {m : ℝ} (hm : 0<m) (δ : Fin 3 → ℝ) (hs : ∀ i,0<δ i)
    {J C O : Type*} [Fintype J] [Fintype C] [Fintype O] {n : ℕ} {v₀ : ℝ}
    (c : GradedGaugeCutoff v₀) (hv : 0<v₀)
    (src dst : Fin n → Option (Fin n)) (a b : J → Option (Fin n)) (p : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (A : C → CTRootedSource (GradedChordSpace J) P K) (us : C → List P) (k : C → K)
    (B : O → CTRootedSource (GradedChordSpace J) P K) (e : O → CTExternal (Fin 4) (GradedChordSpace J) P K) :
    let M := spinModel S v hκ hr hm δ hs
    Integrable (ctTorusGraph M c r src dst a b p tree chord
      (fun i => (A i).action M.rooted) us k
      (fun i => ((B i).action M.rooted).openRow (e i))) (ctDepthMeasure J C) := by
  intro M
  exact ct_torus_graph_absolute M c hv hr src dst a b p tree chord _ us k _
    (fun i => ((B i).action M.rooted).open_row_bound (e i))

end UV.SectorPlane
