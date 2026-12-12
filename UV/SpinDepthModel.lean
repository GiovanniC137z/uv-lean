import UV.GaussianSymbol
import UV.ContinueOrderedCurrentRootResolvent
import UV.ContinueTwoBandGradedRouting
import UV.CliffordWard

/-! Four Hermitian charged slots, an onsite grading, and the spatial
Dirac derivative of the heat step at geometric depth r. -/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator SchwartzMap

namespace UV.SectorPlane

structure SpinClifford where
  β : DiracMatrix
  α : Fin 3 → DiracMatrix
  β_hermitian : β.IsHermitian
  α_hermitian : ∀ i, (α i).IsHermitian
  β_square : β*β=1
  odd : ∀ i, β*α i=-(α i*β)
  clifford : ∀ i j, α i*α j+α j*α i=if i=j then 2 • (1:DiracMatrix) else 0

/-- The usual four-slot Euclidean gamma realization witnesses consistency
of the Clifford and grading requirements. -/
def standardSpinClifford : SpinClifford where
  β := euclideanGamma 0
  α := fun i => euclideanGamma i.succ
  β_hermitian := euclideanGamma_isHermitian _
  α_hermitian := fun _ => euclideanGamma_isHermitian _
  β_square := by
    have h := euclideanGamma_clifford 0 0
    rw [if_pos rfl,two_smul] at h
    apply smul_right_injective DiracMatrix (by norm_num : (2:ℝ)≠0)
    simpa only [two_smul] using h
  odd := fun i => eq_neg_of_add_eq_zero_left
    ((euclideanGamma_clifford 0 i.succ).trans (if_neg (Fin.succ_ne_zero i).symm))
  clifford := fun i j => by simpa only [Fin.succ_inj] using euclideanGamma_clifford i.succ j.succ

namespace SpinClifford

variable (S : SpinClifford)

def slash : Spatial →L[ℝ] DiracMatrix :=
  LinearMap.toContinuousLinearMap {
    toFun := fun k => ∑ i, (k i:ℝ) • S.α i
    map_add' := fun k q => by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := fun t k => by simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.smul_sum,smul_smul] }

theorem slash_apply (k : Spatial) : S.slash k = ∑ i, k i • S.α i := rfl

theorem slash_hermitian (k : Spatial) : (S.slash k).IsHermitian := by
  change (S.slash k)ᴴ=S.slash k
  rw [slash_apply,conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_smul,(S.α_hermitian i).eq,star_trivial]

theorem slash_odd (k : Spatial) : S.β*S.slash k = -(S.slash k*S.β) := by
  rw [slash_apply,Matrix.mul_sum,Matrix.sum_mul,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul,Matrix.smul_mul,S.odd,smul_neg]

theorem slash_square (k : Spatial) : S.slash k*S.slash k = ‖k‖^2 • (1:DiracMatrix) := by
  have ant (i) : S.α i*S.slash k + S.slash k*S.α i = k i • (2 • (1:DiracMatrix)) := by
    rw [slash_apply,Matrix.mul_sum,Matrix.sum_mul,←Finset.sum_add_distrib]
    simp only [Matrix.mul_smul,Matrix.smul_mul,←smul_add,S.clifford]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg hj.symm,smul_zero]
    · simp
  apply smul_right_injective DiracMatrix (by norm_num : (2:ℝ)≠0)
  dsimp only
  rw [two_smul,EuclideanSpace.norm_sq_eq,Finset.sum_smul,Finset.smul_sum]
  conv_lhs =>
    lhs; lhs; rw [slash_apply]
  conv_lhs =>
    rhs; rhs; rw [slash_apply]
  rw [Matrix.sum_mul,Matrix.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,←smul_add,ant,Real.norm_eq_abs,sq_abs,
    ←smul_assoc,smul_eq_mul,←pow_two,smul_comm (2:ℝ),two_smul,two_smul]

end SpinClifford

private def spinWidth {τ : ℝ} (hτ : 0<τ) : Spatial ≃L[ℝ] Spatial :=
  (LinearEquiv.smulOfUnit (M:=Spatial)
    (Units.mk0 (sqrt τ) (sqrt_pos.mpr hτ).ne')).toContinuousLinearEquiv

def spinSymbol (S : SpinClifford) (v : ℝ) {κ r : ℝ} (hκ : 0<κ) (hr : 0<r) :
    𝓢(Spatial,DiracMatrix) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) (v • S.slash).hasTemperateGrowth
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (spinWidth (mul_pos hκ hr)) UV.GaussianSymbol.gaussian)

theorem spin_symbol_apply (S : SpinClifford) (v : ℝ) {κ r : ℝ} (hκ : 0<κ) (hr : 0<r) (k : Spatial) :
    spinSymbol S v hκ hr k = (v*exp (-(κ*r*‖k‖^2))) • S.slash k := by
  change exp (-‖sqrt (κ*r) • k‖^2) • (v • S.slash k) = _
  rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (mul_pos hκ hr).le,
    smul_smul,mul_comm]

def spinHopping (S : SpinClifford) (v : ℝ) {κ r : ℝ} (hκ : 0<κ) (hr : 0<r) :
    RootedHopping (Fin 4) where
  data := fun k => {
    beta := S.β
    hop := spinSymbol S v hκ hr k
    betaHermitian := S.β_hermitian
    hopHermitian := by
      rw [spin_symbol_apply]
      unfold Matrix.IsHermitian
      rw [conjTranspose_smul,star_trivial,(S.slash_hermitian k).eq]
    involution := S.β_square
    odd := by rw [spin_symbol_apply,Matrix.mul_smul,Matrix.smul_mul,S.slash_odd,smul_neg] }
  beta := S.β
  symbol := spinSymbol S v hκ hr
  grading := fun _ => rfl
  hopping := fun _ => rfl

def spinModel (S : SpinClifford) (v : ℝ) {κ r m : ℝ} (hκ : 0<κ) (hr : 0<r) (hm : 0<m)
    (spacing : Fin 3 → ℝ) (hs : ∀ i,0<spacing i) : GradedMatterModel (Fin 4) where
  mass := m
  mass_pos := hm
  spacing := spacing
  spacing_pos := hs
  carrier := (spinHopping S v hκ hr).data
  grading := S.β
  fixed := fun _ => rfl
  symbol := spinSymbol S v hκ hr
  hopping := fun _ => rfl

end UV.SectorPlane
