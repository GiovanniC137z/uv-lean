import UV.CompletionDiracMaxwellField
import UV.ExpandedFredholmAnalyticDiracCompletion
import Mathlib.Tactic.Abel

/-! Symmetry and chiral oddness of the actual transverse Maxwell interaction.

The proof groups the four incoming spin coordinates into a finite matrix
block. Taking its adjoint exchanges the two Fourier momenta. The reality
pairing of the Maxwell field is exactly the scalar identity needed by
this exchange. Absolute operator summability is inherited from the
already constructed nuclear family; no symmetry premise is introduced.
-/

noncomputable section
open Filter Matrix
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace UV.ExpandedFredholm

/-- The concrete Fourier-spin atoms form a complete orthonormal family. -/
theorem maxwell_basis_orthonormal :
    Orthonormal ℂ (fun p : MaxwellMomentum × Fin 4 => maxwellBasis p.1 p.2) := by
  apply orthonormal_iff_ite.mpr
  rintro ⟨n, a⟩ ⟨m, d⟩
  rw [maxwell_basis_inner]
  by_cases h : n = m
  · subst m
    simp [maxwellBasis, lp.single_apply, EuclideanSpace.single_apply, Prod.mk.injEq]
  · simp [maxwellBasis, lp.single_apply, h, Prod.mk.injEq]

def maxwellFourierBasis : HilbertBasis (MaxwellMomentum × Fin 4) ℂ MaxwellSpinorSpace :=
  HilbertBasis.mkOfOrthogonalEqBot maxwell_basis_orthonormal (by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    apply lp.ext
    funext n
    apply PiLp.ext
    intro a
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (n, a))) hx
    simpa only [maxwell_basis_inner, lp.coeFn_zero, Pi.zero_apply, PiLp.zero_apply] using h)

theorem maxwell_fourier_basis_apply (p : MaxwellMomentum × Fin 4) :
    maxwellFourierBasis p = maxwellBasis p.1 p.2 :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p

theorem maxwell_fourier_basis_coordinate (p : MaxwellMomentum × Fin 4)
    (ψ : MaxwellSpinorSpace) :
    inner ℂ (maxwellFourierBasis p) ψ = ψ p.1 p.2 := by
  rw [maxwell_fourier_basis_apply, maxwell_basis_inner]

abbrev MaxwellPhotonIndex := Fin 4 × (MaxwellMomentum × MaxwellMomentum)

def maxwellSpinBlock (μ : Fin 4) (j k : MaxwellMomentum) :
    MaxwellSpinorSpace →L[ℂ] MaxwellSpinorSpace :=
  ∑ a : Fin 4, nuclearRankOne (maxwellBasis k a)
    (lp.single 2 j (maxwellGammaBasis μ a))

private theorem maxwell_spinor_reconstruction (v : DiracSpinor) :
    (∑ a : Fin 4, v a • EuclideanSpace.single a (1 : ℂ)) = v := by
  ext b
  change (PiLp.projₗ (𝕜 := ℂ) (β := fun _ : Fin 4 => ℂ) 2 b)
    (∑ a : Fin 4, v a • EuclideanSpace.single a (1 : ℂ)) = v b
  rw [map_sum]
  change (∑ a : Fin 4, v a * EuclideanSpace.single a (1 : ℂ) b) = v b
  simp [EuclideanSpace.single_apply]

theorem maxwell_spin_block_apply (μ : Fin 4) (j k : MaxwellMomentum)
    (ψ : MaxwellSpinorSpace) :
    maxwellSpinBlock μ j k ψ = lp.single 2 j
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (euclideanGamma μ) (ψ k)) := by
  simp only [maxwellSpinBlock, ContinuousLinearMap.sum_apply,
    nuclear_rank_one_apply, maxwell_basis_inner, maxwellGammaBasis]
  let J := lp.singleContinuousLinearMap ℂ (fun _ : MaxwellMomentum => DiracSpinor) 2 j
  let G := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (euclideanGamma μ)
  change (∑ a : Fin 4, ψ k a • J (G (EuclideanSpace.single a (1 : ℂ)))) = J (G (ψ k))
  calc
    _ = J (G (∑ a : Fin 4, ψ k a • EuclideanSpace.single a (1 : ℂ))) := by
      simp only [map_sum, map_smul]
    _ = _ := by rw [maxwell_spinor_reconstruction]

theorem maxwell_gamma_basis_apply (μ a b : Fin 4) :
    maxwellGammaBasis μ a b = euclideanGamma μ b a := by
  change (euclideanGamma μ *ᵥ Pi.single a (1 : ℂ)) b = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem maxwell_gamma_adjoint (μ : Fin 4) :
    (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (euclideanGamma μ)).adjoint =
      Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (euclideanGamma μ) := by
  have h := congrArg (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ))
    (euclideanGamma_isHermitian μ).eq
  change Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (star (euclideanGamma μ)) = _ at h
  simpa only [map_star, ContinuousLinearMap.star_eq_adjoint] using h

theorem maxwell_spin_block_adjoint (μ : Fin 4) (j k : MaxwellMomentum) :
    (maxwellSpinBlock μ j k).adjoint = maxwellSpinBlock μ k j := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro ψ χ
  rw [maxwell_spin_block_apply, maxwell_spin_block_apply,
    lp.inner_single_left, lp.inner_single_right]
  let G := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (euclideanGamma μ)
  calc
    inner ℂ (G (ψ j)) (χ k) = inner ℂ (G.adjoint (ψ j)) (χ k) := by
      rw [show G.adjoint = G from maxwell_gamma_adjoint μ]
    _ = inner ℂ (ψ j) (G (χ k)) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _

theorem maxwell_chirality_single (j : MaxwellMomentum) (v : DiracSpinor) :
    diracChiralityOp MaxwellMomentum (lp.single 2 j v) =
      lp.single 2 j (diracChiralityFiber v) := by
  apply lp.ext
  funext k
  by_cases hk : k = j
  · subst k
    simp only [dirac_chirality_apply, lp.single_apply_self]
  · simp only [dirac_chirality_apply, lp.single_apply_ne 2 _ _ hk, map_zero]

theorem maxwell_gamma_chirality (μ : Fin 4) :
    diracChiralityFiber *
        Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (euclideanGamma μ) *
        diracChiralityFiber =
      -Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (euclideanGamma μ) := by
  have hmat : diracGamma5 * euclideanGamma μ * diracGamma5 = -euclideanGamma μ := by
    rw [dirac_gamma5_anticommutes, neg_mul, mul_assoc,
      dirac_gamma5_square, Matrix.mul_one]
  simpa only [map_mul, map_neg, diracChiralityFiber] using
    congrArg (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) hmat

theorem maxwell_spin_block_chirality (μ : Fin 4) (j k : MaxwellMomentum) :
    diracChiralityOp MaxwellMomentum * maxwellSpinBlock μ j k *
        diracChiralityOp MaxwellMomentum = -maxwellSpinBlock μ j k := by
  apply ContinuousLinearMap.ext
  intro ψ
  change diracChiralityOp MaxwellMomentum
      (maxwellSpinBlock μ j k (diracChiralityOp MaxwellMomentum ψ)) =
    -(maxwellSpinBlock μ j k ψ)
  rw [maxwell_spin_block_apply, maxwell_chirality_single, dirac_chirality_apply,
    maxwell_spin_block_apply]
  let G := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (euclideanGamma μ)
  let J := lp.singleContinuousLinearMap ℂ (fun _ : MaxwellMomentum => DiracSpinor) 2 j
  have hspin := congrArg (fun T : DiracSpinor →L[ℂ] DiracSpinor => T (ψ k))
    (maxwell_gamma_chirality μ)
  change diracChiralityFiber (G (diracChiralityFiber (ψ k))) = -(G (ψ k)) at hspin
  change J (diracChiralityFiber (G (diracChiralityFiber (ψ k)))) = -(J (G (ψ k)))
  exact (congrArg J hspin).trans (map_neg J (G (ψ k)))

def maxwellPhotonCoefficient (L : ℝ) (x : MaxwellCoefficientSpace)
    (t : MaxwellPhotonIndex) : ℂ :=
  ((maxwellPoisson L (t.2.2 + t.2.1) * maxwellPoisson L t.2.2 : ℝ) : ℂ) *
    maxwellTransverseCoefficientMap L t.2.1 t.1 x

def maxwellPhotonBlock (L : ℝ) (x : MaxwellCoefficientSpace)
    (t : MaxwellPhotonIndex) : MaxwellSpinorSpace →L[ℂ] MaxwellSpinorSpace :=
  maxwellPhotonCoefficient L x t • maxwellSpinBlock t.1 (t.2.2 + t.2.1) t.2.2

theorem maxwell_photon_block_basis_entry (L : ℝ) (x : MaxwellCoefficientSpace)
    (μ : Fin 4) (p h j k : MaxwellMomentum) (b a : Fin 4) :
    inner ℂ (maxwellBasis j b)
        (maxwellPhotonBlock L x (μ, (p, h)) (maxwellBasis k a)) =
      if h = k ∧ h + p = j then
        maxwellPhotonCoefficient L x (μ, (p, h)) * euclideanGamma μ b a else 0 := by
  rw [maxwellPhotonBlock, ContinuousLinearMap.smul_apply, inner_smul_right,
    maxwell_spin_block_apply, maxwell_basis_inner]
  by_cases hk : h = k
  · subst h
    have hb : maxwellBasis k a k = EuclideanSpace.single a (1 : ℂ) :=
      lp.single_apply_self 2 k _
    rw [hb]
    change maxwellPhotonCoefficient L x (μ, (p, k)) *
      (lp.single 2 (k + p) (maxwellGammaBasis μ a) : MaxwellSpinorSpace) j b = _
    by_cases hj : k + p = j
    · subst j
      simp [maxwell_gamma_basis_apply]
    · rw [lp.single_apply_ne 2 _ _ (Ne.symm hj)]
      simp [hj]
  · have hb : maxwellBasis k a h = 0 := lp.single_apply_ne 2 k _ hk
    rw [hb, map_zero, lp.single_zero]
    simp [hk]

def maxwellPhotonReverse : MaxwellPhotonIndex ≃ MaxwellPhotonIndex where
  toFun t := (t.1, (-t.2.1, t.2.2 + t.2.1))
  invFun t := (t.1, (-t.2.1, t.2.2 + t.2.1))
  left_inv t := by rcases t with ⟨μ, p, k⟩; simp
  right_inv t := by rcases t with ⟨μ, p, k⟩; simp

theorem maxwell_photon_coefficient_reverse (L : ℝ) (x : MaxwellCoefficientSpace)
    (t : MaxwellPhotonIndex) :
    maxwellPhotonCoefficient L x (maxwellPhotonReverse t) =
      conj (maxwellPhotonCoefficient L x t) := by
  rcases t with ⟨μ, p, k⟩
  simp only [maxwellPhotonCoefficient, maxwellPhotonReverse, Equiv.coe_fn_mk,
    add_neg_cancel_right, maxwell_transverse_coefficient_neg, map_mul,
    Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem maxwell_photon_block_adjoint (L : ℝ) (x : MaxwellCoefficientSpace)
    (t : MaxwellPhotonIndex) :
    (maxwellPhotonBlock L x t).adjoint =
      maxwellPhotonBlock L x (maxwellPhotonReverse t) := by
  rw [maxwellPhotonBlock, LinearIsometryEquiv.map_smulₛₗ, maxwell_spin_block_adjoint,
    maxwellPhotonBlock, maxwell_photon_coefficient_reverse]
  rcases t with ⟨μ, p, k⟩
  simp only [maxwellPhotonReverse, Equiv.coe_fn_mk, add_neg_cancel_right]

theorem maxwell_photon_block_chirality (L : ℝ) (x : MaxwellCoefficientSpace)
    (t : MaxwellPhotonIndex) :
    diracChiralityOp MaxwellMomentum * maxwellPhotonBlock L x t *
        diracChiralityOp MaxwellMomentum = -maxwellPhotonBlock L x t := by
  apply ContinuousLinearMap.ext
  intro ψ
  have h := congrArg (fun A : MaxwellSpinorSpace →L[ℂ] MaxwellSpinorSpace => A ψ)
    (maxwell_spin_block_chirality t.1 (t.2.2 + t.2.1) t.2.2)
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply] at h
  simp only [maxwellPhotonBlock, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, map_smul]
  rw [h, smul_neg]

def maxwellPhotonSpinEquiv : MaxwellPhotonIndex × Fin 4 ≃ MaxwellNuclearIndex where
  toFun t := ((t.1.1, t.2), t.1.2)
  invFun i := ((i.1.1, i.2), i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem maxwell_rank_one_smul_right (v u : MaxwellSpinorSpace) (c : ℂ) :
    nuclearRankOne v (c • u) = c • nuclearRankOne v u := by
  apply ContinuousLinearMap.ext
  intro ψ
  change inner ℂ v ψ • (c • u) = c • (inner ℂ v ψ • u)
  exact smul_comm _ _ _

theorem maxwell_photon_block_eq_spin_sum (L : ℝ) (x : MaxwellCoefficientSpace)
    (t : MaxwellPhotonIndex) :
    maxwellPhotonBlock L x t =
      ∑ a : Fin 4, nuclearRankOne (maxwellNuclearLeft (maxwellPhotonSpinEquiv (t, a)))
        (maxwellTransverseNuclearVector L (maxwellPhotonSpinEquiv (t, a)) x) := by
  simp only [maxwellPhotonBlock, maxwellPhotonCoefficient, maxwellSpinBlock,
    Finset.smul_sum, maxwellPhotonSpinEquiv, Equiv.coe_fn_mk,
    maxwellNuclearLeft, maxwellTransverseNuclearVector,
    ← MulAction.mul_smul, maxwell_rank_one_smul_right]

theorem maxwell_photon_blocks_summable {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) : Summable (maxwellPhotonBlock L x) := by
  have hs := nuclear_operator_summable maxwellNuclearLeft
    (fun i => maxwellTransverseNuclearVector L i x)
    (maxwell_transverse_nuclear_family_summable hL x)
  have hr : Summable (fun t : MaxwellPhotonIndex × Fin 4 =>
      nuclearRankOne (maxwellNuclearLeft (maxwellPhotonSpinEquiv t))
        (maxwellTransverseNuclearVector L (maxwellPhotonSpinEquiv t) x)) := by
    simpa only [Function.comp_def] using (maxwellPhotonSpinEquiv.summable_iff).mpr hs
  simpa only [tsum_fintype, ← maxwell_photon_block_eq_spin_sum] using hr.prod

def maxwellTransverseInteraction (L : ℝ) (x : MaxwellCoefficientSpace) :
    MaxwellSpinorSpace →L[ℂ] MaxwellSpinorSpace :=
  nuclearOperator maxwellNuclearLeft (fun i => maxwellTransverseNuclearVector L i x)

theorem maxwell_transverse_interaction_eq_blocks {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) :
    maxwellTransverseInteraction L x = ∑' t, maxwellPhotonBlock L x t := by
  have hs := nuclear_operator_summable maxwellNuclearLeft
    (fun i => maxwellTransverseNuclearVector L i x)
    (maxwell_transverse_nuclear_family_summable hL x)
  have hr : Summable (fun t : MaxwellPhotonIndex × Fin 4 =>
      nuclearRankOne (maxwellNuclearLeft (maxwellPhotonSpinEquiv t))
        (maxwellTransverseNuclearVector L (maxwellPhotonSpinEquiv t) x)) := by
    simpa only [Function.comp_def] using (maxwellPhotonSpinEquiv.summable_iff).mpr hs
  unfold maxwellTransverseInteraction nuclearOperator
  rw [← maxwellPhotonSpinEquiv.tsum_eq]
  change (∑' t : MaxwellPhotonIndex × Fin 4,
    nuclearRankOne (maxwellNuclearLeft (maxwellPhotonSpinEquiv t))
      (maxwellTransverseNuclearVector L (maxwellPhotonSpinEquiv t) x)) = _
  rw [hr.tsum_prod]
  simp only [tsum_fintype, ← maxwell_photon_block_eq_spin_sum]

/-- The physical vertex has exactly the two charged Poisson end factors.
There is no additional photon-transfer smoothing factor. -/
theorem maxwell_transverse_interaction_basis_entry {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (j k : MaxwellMomentum) (b a : Fin 4) :
    inner ℂ (maxwellBasis j b)
        (maxwellTransverseInteraction L x (maxwellBasis k a)) =
      ((maxwellPoisson L j * maxwellPoisson L k : ℝ) : ℂ) *
        ∑ μ : Fin 4, maxwellTransverseCoefficientMap L (j - k) μ x * euclideanGamma μ b a := by
  let F : MaxwellPhotonIndex → ℂ := fun t => inner ℂ (maxwellBasis j b)
    (maxwellPhotonBlock L x t (maxwellBasis k a))
  have hsum := ((ContinuousLinearMap.apply ℂ MaxwellSpinorSpace (maxwellBasis k a)).hasSum
    (maxwell_photon_blocks_summable hL x).hasSum).mapL (innerSL ℂ (maxwellBasis j b))
  change HasSum F (inner ℂ (maxwellBasis j b)
    ((∑' t, maxwellPhotonBlock L x t) (maxwellBasis k a))) at hsum
  rw [← maxwell_transverse_interaction_eq_blocks hL x] at hsum
  have hshift : k + (j - k) = j := by abel
  have hone (μ : Fin 4) : (∑' q : MaxwellMomentum × MaxwellMomentum, F (μ, q)) =
      ((maxwellPoisson L j * maxwellPoisson L k : ℝ) : ℂ) *
        (maxwellTransverseCoefficientMap L (j - k) μ x * euclideanGamma μ b a) := by
    rw [tsum_eq_single (j - k, k)]
    · simp only [F, maxwell_photon_block_basis_entry, hshift, and_self,
        if_true, maxwellPhotonCoefficient]
      ring
    · intro q hq
      dsimp only [F]
      rw [maxwell_photon_block_basis_entry]
      split_ifs with h
      · exfalso
        apply hq
        apply Prod.ext
        · calc
            q.1 = (q.2 + q.1) - q.2 := by abel
            _ = j - k := by rw [h.2, h.1]
        · exact h.1
      · rfl
  calc
    _ = ∑' t, F t := hsum.tsum_eq.symm
    _ = ∑' μ, ∑' q, F (μ, q) := hsum.summable.tsum_prod
    _ = ∑ μ : Fin 4, ((maxwellPoisson L j * maxwellPoisson L k : ℝ) : ℂ) *
        (maxwellTransverseCoefficientMap L (j - k) μ x * euclideanGamma μ b a) := by
      simp only [hone, tsum_fintype]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The matrix entry of the actual free inverse followed by the physical
interaction. This is the literal Dirac/photon vertex used in the routing
estimates, with the unsmoothed transverse Fourier coefficient. -/
theorem maxwell_transverse_dirac_vertex_entry {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (x : MaxwellCoefficientSpace) (j k : MaxwellMomentum) (b a : Fin 4) :
    inner ℂ (maxwellBasis j b)
        ((freeDiracInverse hm maxwellMomentum * maxwellTransverseInteraction L x)
          (maxwellBasis k a)) =
      ((maxwellPoisson L j * maxwellPoisson L k : ℝ) : ℂ) *
        ∑ μ : Fin 4, maxwellTransverseCoefficientMap L (j - k) μ x *
          (freeDiracPropagator m (maxwellMomentum j) * euclideanGamma μ) b a := by
  have hentry (c : Fin 4) :
      maxwellTransverseInteraction L x (maxwellBasis k a) j c =
        ((maxwellPoisson L j * maxwellPoisson L k : ℝ) : ℂ) *
          ∑ μ : Fin 4, maxwellTransverseCoefficientMap L (j - k) μ x * euclideanGamma μ c a := by
    simpa only [maxwell_basis_inner] using
      maxwell_transverse_interaction_basis_entry hL x j k c a
  rw [maxwell_basis_inner, ContinuousLinearMap.mul_apply, free_dirac_inverse_apply]
  change (∑ c : Fin 4, freeDiracPropagator m (maxwellMomentum j) b c *
    maxwellTransverseInteraction L x (maxwellBasis k a) j c) = _
  simp only [hentry, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem maxwell_transverse_interaction_adjoint {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) :
    (maxwellTransverseInteraction L x).adjoint = maxwellTransverseInteraction L x := by
  have hs := maxwell_photon_blocks_summable hL x
  let A := ContinuousLinearMap.adjoint (𝕜 := ℂ)
    (E := MaxwellSpinorSpace) (F := MaxwellSpinorSpace)
  have ha := hs.hasSum.map A.toLinearEquiv.toLinearMap.toAddMonoidHom A.continuous
  rw [maxwell_transverse_interaction_eq_blocks hL x]
  calc
    _ = ∑' t, (maxwellPhotonBlock L x t).adjoint := ha.tsum_eq.symm
    _ = ∑' t, maxwellPhotonBlock L x (maxwellPhotonReverse t) :=
      tsum_congr (maxwell_photon_block_adjoint L x)
    _ = _ := maxwellPhotonReverse.tsum_eq _

theorem maxwell_transverse_interaction_symmetric {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) :
    (maxwellTransverseInteraction L x).toLinearMap.IsSymmetric := by
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mp
    (maxwell_transverse_interaction_adjoint hL x).symm

theorem maxwell_transverse_interaction_chirality {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) :
    diracChiralityOp MaxwellMomentum * maxwellTransverseInteraction L x *
        diracChiralityOp MaxwellMomentum = -maxwellTransverseInteraction L x := by
  have hs := maxwell_photon_blocks_summable hL x
  have hsum := (hs.hasSum.mul_left (diracChiralityOp MaxwellMomentum)).mul_right
    (diracChiralityOp MaxwellMomentum)
  rw [maxwell_transverse_interaction_eq_blocks hL x]
  calc
    _ = ∑' t, diracChiralityOp MaxwellMomentum * maxwellPhotonBlock L x t *
        diracChiralityOp MaxwellMomentum := hsum.tsum_eq.symm
    _ = ∑' t, -maxwellPhotonBlock L x t :=
      tsum_congr (maxwell_photon_block_chirality L x)
    _ = _ := tsum_neg

/-- Positivity now follows for the constructed transverse field, with
only positive mass, positive smoothing depth, and real charge as premises. -/
theorem maxwell_transverse_dirac_det_re_pos {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (x : MaxwellCoefficientSpace) (e : ℝ) :
    0 < (diracNuclearDet hm maxwellMomentum maxwellNuclearLeft
      (fun i => maxwellTransverseNuclearVector L i x) (e : ℂ)).re := by
  exact dirac_nuclear_det_re_pos hm maxwellMomentum maxwellNuclearLeft
    (fun i => maxwellTransverseNuclearVector L i x)
    (maxwell_transverse_nuclear_family_summable hL x)
    (maxwell_transverse_interaction_symmetric hL x)
    (maxwell_transverse_interaction_chirality hL x) e

end UV.ExpandedFredholm
