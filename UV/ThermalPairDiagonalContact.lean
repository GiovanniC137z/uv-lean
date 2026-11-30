import UV.ThermalPairTransitions
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Diagonal contact identities on a common invariant spectral domain. -/
noncomputable section
namespace UV.ThermalPair
open scoped ComplexInnerProductSpace ENNReal

variable {D K ι : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Parseval on the ambient Hilbert space computes the diagonal double
commutator on the common (possibly incomplete) invariant operator domain.
In particular, the energy-weighted real series is absolutely summable for
each eigenvector. The matrix elements use the row convention of `gibbsSpectrum`. -/
theorem diagonal_contact_hasSum_complex
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (H A : D →ₗ[ℂ] D) (hs : H.IsSymmetric) (asym : A.IsSymmetric)
    (E : ι → ℝ) (eig : ∀ i, H (u i)=(E i : ℂ) • u i) (i : ι) :
    let C := H.comp A-A.comp H
    HasSum (fun j => ((2*(E j-E i)*‖⟪u i,A (u j)⟫‖^2 : ℝ) : ℂ))
      ⟪u i,(A.comp C-C.comp A) (u i)⟫ := by
  intro C
  have diag : ⟪u i,(A.comp C-C.comp A) (u i)⟫ = 2*⟪A (u i),C (u i)⟫ := by
    simp only [C,LinearMap.sub_apply,LinearMap.comp_apply,inner_sub_right,map_sub,eig,
      map_smul,inner_smul_right]
    rw [←hs (u i) (A (A (u i))),eig,inner_smul_left,Complex.conj_ofReal,
      ←asym (u i) (H (A (u i))),←asym (u i) (A (u i))]
    ring
  have sum := (b.hasSum_inner_mul_inner (embed (A (u i))) (embed (C (u i)))).mul_left (2:ℂ)
  rw [embed.inner_map_map,←diag] at sum
  apply sum.congr_fun
  intro j
  have entry := eigen_commutator H A hs (eig j) (eig i)
  change ⟪u j,C (u i)⟫ = _ at entry
  rw [←basis j, embed.inner_map_map,embed.inner_map_map,entry]
  have swap : ⟪A (u i),u j⟫ = ⟪u i,A (u j)⟫ := asym _ _
  have prod : ⟪A (u i),u j⟫ * ⟪u j,A (u i)⟫ = ((‖⟪u i,A (u j)⟫‖^2 : ℝ) : ℂ) := by
    have coeff : ⟪u j,A (u i)⟫ = (starRingEnd ℂ) ⟪A (u i),u j⟫ :=
      (inner_conj_symm (𝕜:=ℂ) _ _).symm
    rw [coeff,Complex.mul_conj,Complex.normSq_eq_norm_sq,swap]
  change _ = 2*(⟪A (u i),u j⟫*(((E j-E i:ℝ):ℂ)*⟪u j,A (u i)⟫))
  rw [show 2*(⟪A (u i),u j⟫*(((E j-E i:ℝ):ℂ)*⟪u j,A (u i)⟫)) =
      ((2*(E j-E i):ℝ):ℂ)*(⟪A (u i),u j⟫*⟪u j,A (u i)⟫) by push_cast; ring,prod,Complex.ofReal_mul]

/-- Real contact moment used in the thermal trace. -/
theorem diagonal_contact_hasSum
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (H A : D →ₗ[ℂ] D) (hs : H.IsSymmetric) (asym : A.IsSymmetric)
    (E : ι → ℝ) (eig : ∀ i, H (u i)=(E i : ℂ) • u i) (i : ι) :
    let C := H.comp A-A.comp H
    HasSum (fun j => 2*(E j-E i)*‖⟪u i,A (u j)⟫‖^2)
      (⟪u i,(A.comp C-C.comp A) (u i)⟫).re := by
  simpa only [Complex.ofReal_re] using
    Complex.hasSum_re (diagonal_contact_hasSum_complex embed b u basis H A hs asym E eig i)

/-- The canonical momentum contact gives the cubic photon moment through
the core equation `[H,A] = −i P`. No energy denominators are divided out,
so zero gaps and degenerate energy levels are allowed. -/
theorem momentum_contact_hasSum
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (H A P : D →ₗ[ℂ] D) (hs : H.IsSymmetric) (ps : P.IsSymmetric)
    (E : ι → ℝ) (eig : ∀ i, H (u i)=(E i : ℂ) • u i)
    (momentum : H.comp A-A.comp H = (-Complex.I) • P) (i : ι) :
    let C := H.comp P-P.comp H
    HasSum (fun j => 2*(E j-E i)^3*‖⟪u i,A (u j)⟫‖^2)
      (⟪u i,(P.comp C-C.comp P) (u i)⟫).re := by
  intro C
  apply (diagonal_contact_hasSum embed b u basis H P hs ps E eig i).congr_fun
  intro j
  have entry := eigen_commutator H A hs (eig i) (eig j)
  rw [momentum,LinearMap.smul_apply,inner_smul_right] at entry
  have norm := congrArg (fun z : ℂ => ‖z‖^2) entry
  simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs] at norm
  rw [norm]
  ring


/-- Parseval for a vector of the common core and its ambient energy basis. -/
theorem core_parseval_squares (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K)
    (u : ι → D) (basis : ∀ i, embed (u i)=b i) (v : D) :
    HasSum (fun j => ‖⟪u j,v⟫‖^2) (‖v‖^2) := by
  have p : HasSum (fun j => ‖⟪b j,embed v⟫‖^2) (‖embed v‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,b.repr_apply_apply,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (b.repr (embed v))
  simpa only [←basis,embed.inner_map_map,embed.norm_map] using p

/-- Global absolute summability needed to pair the two Gibbs orientations.
The input is a weighted graph-norm moment on the operator domain, indexed
only by the initial energy state. Parseval and Young's inequality bound the
full ordered-pair series, without imposing sign or ordering on its gaps. -/
theorem position_contact_summable
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (H A : D →ₗ[ℂ] D) (hs : H.IsSymmetric) (asym : A.IsSymmetric)
    (E : ι → ℝ) (eig : ∀ i, H (u i)=(E i : ℂ) • u i) (p : ι → ℝ) (hp : ∀ i,0≤p i)
    (moment : Summable fun i => p i*(‖A (u i)‖^2+‖(H.comp A-A.comp H) (u i)‖^2)) :
    Summable (fun z : ι × ι => p z.1*(2*(E z.2-E z.1)*‖⟪u z.1,A (u z.2)⟫‖^2)) := by
  let C := H.comp A-A.comp H
  let maj := fun (z : ι × ι) => p z.1*(‖⟪u z.2,A (u z.1)⟫‖^2+‖⟪u z.2,C (u z.1)⟫‖^2)
  have row (i : ι) : HasSum (fun j => maj (i,j)) (p i*(‖A (u i)‖^2+‖C (u i)‖^2)) :=
    ((core_parseval_squares embed b u basis (A (u i))).add (core_parseval_squares embed b u basis (C (u i)))).mul_left _
  have summ : Summable maj := (summable_prod_of_nonneg (fun z => mul_nonneg (hp z.1)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))).mpr ⟨fun i => (row i).summable,by
      change Summable (fun i => ∑' j, maj (i,j))
      simp_rw [(row _).tsum_eq]
      exact moment⟩
  apply Summable.of_norm
  apply summ.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨i,j⟩
  have sym : ‖⟪u i,A (u j)⟫‖=‖⟪u j,A (u i)⟫‖ := by
    rw [←asym, norm_inner_symm]
  have entry := congrArg (fun z : ℂ => ‖z‖) (eigen_commutator H A hs (eig j) (eig i))
  change ‖⟪u j,C (u i)⟫‖ = _ at entry
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at entry
  change ‖p i*(2*(E j-E i)*‖⟪u i,A (u j)⟫‖^2)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i),abs_mul,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (sq_nonneg ‖⟪u i,A (u j)⟫‖),sym]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  change 2 * |E j-E i| * ‖⟪u j,A (u i)⟫‖^2 ≤ ‖⟪u j,A (u i)⟫‖^2+‖⟪u j,C (u i)⟫‖^2
  calc
    _ = 2*‖⟪u j,C (u i)⟫‖*‖⟪u j,A (u i)⟫‖ := by rw [entry]; ring
    _ ≤ _ := by nlinarith [sq_nonneg (‖⟪u j,C (u i)⟫‖-‖⟪u j,A (u i)⟫‖)]

/-- Absolute summability of the cubic-gap ordered-pair series from the
momentum graph-norm moment and the canonical velocity equation. -/
theorem momentum_contact_summable
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (H A P : D →ₗ[ℂ] D) (hs : H.IsSymmetric) (ps : P.IsSymmetric)
    (E : ι → ℝ) (eig : ∀ i, H (u i)=(E i : ℂ) • u i) (p : ι → ℝ) (hp : ∀ i,0≤p i)
    (momentum : H.comp A-A.comp H = (-Complex.I) • P)
    (moment : Summable fun i => p i*(‖P (u i)‖^2+‖(H.comp P-P.comp H) (u i)‖^2)) :
    Summable (fun z : ι × ι => p z.1*(2*(E z.2-E z.1)^3*‖⟪u z.1,A (u z.2)⟫‖^2)) := by
  apply (position_contact_summable embed b u basis H P hs ps E eig p hp moment).congr
  rintro ⟨i,j⟩
  have entry := eigen_commutator H A hs (eig i) (eig j)
  rw [momentum,LinearMap.smul_apply,inner_smul_right] at entry
  have norm := congrArg (fun z : ℂ => ‖z‖^2) entry
  simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs] at norm
  dsimp
  rw [norm]
  ring


end UV.ThermalPair
