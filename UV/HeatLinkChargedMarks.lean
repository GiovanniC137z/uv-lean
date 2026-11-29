import UV.GaussianSymbol
import UV.ContinueCompressedModesRigidity
import UV.ContinueHeatMaxwellSignSphere
import UV.ContinueWilsonFreeDecay

/-! The actual four-dimensional heat-link kinetic symbol and its marked
momentum derivatives. The locked plane supplies a single orthonormal
coordinate map for both the incoming momentum and every polarization. -/

noncomputable section
open Real UV.SectorPlane UV.HeatMaxwell
open scoped Matrix.Norms.L2Operator SchwartzMap ContDiff
namespace UV.HeatLinkMarks

def unitKinetic : 𝓢(OSFourSpace, DiracMatrix) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    compressedCliffordVertex.hasTemperateGrowth UV.GaussianSymbol.gaussian

def kinetic (σ : ℝ) (k : OSFourSpace) : DiracMatrix :=
  exp (-(σ^2*‖k‖^2)) • compressedCliffordVertex k

theorem kinetic_scaled {σ : ℝ} (hσ : 0<σ) (k : OSFourSpace) :
    kinetic σ k = σ⁻¹ • unitKinetic (σ • k) := by
  change _ = σ⁻¹ • (exp (-‖σ • k‖^2) • compressedCliffordVertex (σ • k))
  rw [norm_smul, Real.norm_of_nonneg hσ.le, mul_pow,map_smul]
  unfold kinetic
  rw [smul_comm (exp _) σ,←mul_smul,inv_mul_cancel₀ hσ.ne',one_smul]

theorem kinetic_smooth (σ : ℝ) : ContDiff ℝ ∞ (kinetic σ) :=
  (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)).neg).smul
    compressedCliffordVertex.contDiff

/-- All free inverse norms on the locked Euclidean plane, including the
zero mode, for the massive heat-link operator in equation s6-d. -/
theorem locked_free_inverse {m : ℝ} (hm : 0<m) (σ : ℝ) (k : EuclideanPlaneMomentum) :
    let v := heatSectorCoordinates k
    let d := (m:ℂ) • (1:DiracMatrix) + kinetic σ v
    d⁻¹ = freeDiracPropagator m (exp (-(σ^2*‖k‖^2)) • v) ∧ ‖d⁻¹‖ ≤ m⁻¹ := by
  let v := heatSectorCoordinates k
  let w := exp (-(σ^2*‖k‖^2)) • v
  have hsym : (m:ℂ) • (1:DiracMatrix) + kinetic σ v = freeDiracSymbol m w := by
    change _ = compressedCliffordVertex w + (m:ℂ) • (1:DiracMatrix)
    rw [add_comm,kinetic,show ‖v‖=‖k‖ from heatSectorCoordinates.norm_map k]
    exact congrArg (· + (m:ℂ) • (1:DiracMatrix)) (map_smul compressedCliffordVertex _ _).symm
  have hI := Matrix.inv_eq_right_inv (freeDiracSymbol_mul_propagator hm w)
  change _ = freeDiracPropagator m w ∧ _
  dsimp only
  rw [hsym,hI,wilson_free_propagator_norm hm]
  refine ⟨rfl,inv_anti₀ hm ?_⟩
  exact (Real.le_sqrt hm.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))

def mark {n : ℕ} (σ : ℝ) (u : Fin n → UnitVector OSFourSpace) (k : OSFourSpace) : DiracMatrix :=
  iteratedFDeriv ℝ n (kinetic σ) k (fun i => (u i).val)

theorem mark_continuous {n : ℕ} (σ : ℝ) (u : Fin n → UnitVector OSFourSpace) :
    Continuous (mark σ u) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => OSFourSpace) DiracMatrix
    (fun i => (u i).val)).continuous.comp
      (((kinetic_smooth σ).of_le (show (n:WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).continuous_iteratedFDeriv')

theorem mark_scaled {σ : ℝ} (hσ : 0<σ) {n : ℕ} (u : Fin n → UnitVector OSFourSpace) (k : OSFourSpace) :
    mark σ u k = (σ⁻¹*σ^n) • iteratedFDeriv ℝ n unitKinetic (σ • k) (fun i => (u i).val) := by
  let L : OSFourSpace →L[ℝ] OSFourSpace := σ • ContinuousLinearMap.id ℝ _
  have hs : ContDiff ℝ n (unitKinetic ∘ L) := (unitKinetic.smooth n).comp L.contDiff
  have hfun : kinetic σ = σ⁻¹ • (unitKinetic ∘ L) := funext (kinetic_scaled hσ)
  rw [mark,hfun,iteratedFDeriv_const_smul_apply hs.contDiffAt,L.iteratedFDeriv_comp_right (unitKinetic.smooth n) k (le_refl _)]
  change σ⁻¹ • (iteratedFDeriv ℝ n unitKinetic (σ • k) (fun i => σ • (u i).val)) = _
  rw [ContinuousMultilinearMap.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_smul]

/-- For n+1 actual photon marks, the scale factor is exactly σ^n.
The same constant controls every incoming momentum and unit polarization. -/
theorem marked_decay (n N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (σ : ℝ), 0<σ → ∀ (u : Fin (n+1) → UnitVector OSFourSpace) (k : OSFourSpace),
      (1+‖σ • k‖)^N * ‖mark σ u k‖ ≤ C*σ^n := by
  let C := 2^N * (Finset.Iic (N,n+1)).sup (fun j : ℕ × ℕ => SchwartzMap.seminorm ℝ j.1 j.2) unitKinetic
  have h (x : OSFourSpace) := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (N,n+1)) (le_refl N) (le_refl (n+1)) unitKinetic x
  refine ⟨C,(mul_nonneg (by positivity) (norm_nonneg _)).trans (h 0),?_⟩
  intro σ hσ u k
  let D := iteratedFDeriv ℝ (n+1) unitKinetic (σ • k)
  have hD := D.le_opNorm (fun i => (u i).val)
  have hunit (i : Fin (n+1)) : ‖(u i).val‖ = 1 := (u i).property
  simp only [hunit,Finset.prod_const_one,mul_one] at hD
  rw [mark_scaled hσ,pow_succ',←mul_assoc,inv_mul_cancel₀ hσ.ne',one_mul,norm_smul (σ^n),
    Real.norm_of_nonneg (pow_nonneg hσ.le n)]
  change _ * (σ^n * ‖D (fun i => (u i).val)‖) ≤ _
  rw [mul_left_comm, mul_comm C]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hD (by positivity)).trans (h _)) (pow_nonneg hσ.le n)

/-- Contraction of the unsampled straight one-photon vertex on the
locked plane is exactly the finite difference of the free symbol.
This holds at nonzero transfer and at zero transfer. -/
theorem locked_one_mark_ward (e m σ : ℝ) (k p : EuclideanPlaneMomentum) :
    let d := fun q : EuclideanPlaneMomentum => (m:ℂ) • (1:DiracMatrix) + kinetic σ (heatSectorCoordinates q)
    (∫ t in (0:ℝ)..1, e • (fderiv ℝ d (k+t • p) p)) = e • (d (k+p)-d k) := by
  intro d
  have hF : ContDiff ℝ 1 d := contDiff_const.add
    (((kinetic_smooth σ).of_le (by exact_mod_cast le_top)).comp heatSectorCoordinates.contDiff)
  let u := fun t : ℝ => fderiv ℝ d (k+t • p) p
  have hT : Continuous (fun t : ℝ => k+t • p) := by fun_prop
  have hu : Continuous u := ((hF.continuous_fderiv le_rfl).comp hT).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => d (k+s • p)) (u t) t := by
    have hA : HasDerivAt (fun s : ℝ => k+s • p) p t := by
      simpa only [one_smul] using (hasDerivAt_id t).smul_const p |>.const_add k
    exact ((hF.differentiable le_rfl).differentiableAt.hasFDerivAt).comp_hasDerivAt t hA
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) (hu.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul]
  exact congrArg (e • ·) (by simpa only [zero_smul,one_smul,add_zero,u] using h)

def lockedUnit (u : UnitVector EuclideanPlaneMomentum) : UnitVector OSFourSpace :=
  ⟨heatSectorCoordinates u.val,(heatSectorCoordinates.norm_map _).trans u.property⟩

theorem locked_mark {n : ℕ} (σ : ℝ) (u : Fin n → UnitVector EuclideanPlaneMomentum)
    (k : EuclideanPlaneMomentum) :
    iteratedFDeriv ℝ n (kinetic σ ∘ heatSectorCoordinates) k (fun i => (u i).val) =
      mark σ (fun i => lockedUnit (u i)) (heatSectorCoordinates k) := by
  let L := heatSectorCoordinates.toContinuousLinearEquiv.toContinuousLinearMap
  change iteratedFDeriv ℝ n (kinetic σ ∘ L) k _ = _
  rw [L.iteratedFDeriv_comp_right ((kinetic_smooth σ).of_le (by exact_mod_cast le_top)) k (le_refl _)]
  rfl

end UV.HeatLinkMarks
