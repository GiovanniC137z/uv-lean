import UV.WilsonSoftDeterminant
import UV.TorBubbleDensity

/-! One determinant with all oriented transfers present at once. The
cutoff operator acts on all carrier and spin indices simultaneously. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
namespace UV.SoftMass.Torus

section Affine
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def action (D U V : Matrix ι ι ℂ) (s t : ℂ) :=
  -Complex.log ((D+s • U+t • V).det / D.det)

theorem affine_mixed {D S : Matrix ι ι ℂ} (h : D*S=1) (U V : Matrix ι ι ℂ) :
    deriv (fun s => deriv (action D U V s) 0) 0 = (S*U*S*V).trace := by
  let F := fun s t : ℂ => D+s • U+t • V
  have h0 : F 0 0 = D := by simp [F]
  have u : IsUnit (F 0 0) := by
    rw [h0]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b:=S.det) (by rw [←det_mul,h,det_one])))
  have h1 : HasDerivAt (fun s => F s 0) U 0 := by
    simpa [F] using ((hasDerivAt_id' (0:ℂ)).smul_const U).const_add D
  have h2 (s : ℂ) : HasDerivAt (F s) V 0 := by
    simpa [F] using ((hasDerivAt_id' (0:ℂ)).smul_const V).const_add (D+s • U)
  have w : HasDerivAt (fun s => deriv (F s) 0) 0 0 := by
    simp_rw [fun s => (h2 s).deriv]
    exact hasDerivAt_const _ _
  have e := WilsonSoft.finite_mixed_relative u h1
    (.of_forall fun s => (h2 s).differentiableAt) w (h2 0).deriv
  have si : Ring.inverse D = S := by
    rw [←Matrix.nonsing_inv_eq_ringInverse]
    exact Matrix.inv_eq_right_inv h
  simp only [si,mul_zero,trace_zero,sub_zero,h0] at e
  exact e
end Affine

variable {K : Type} [Fintype K] [DecidableEq K]

def pack (U : K → K → DiracMatrix) : Matrix (K × Fin 4) (K × Fin 4) ℂ :=
  of fun a b => U a.1 b.1 a.2 b.2

def localSpin (D : K → DiracMatrix) := pack fun a b => if a=b then D a else 0

theorem local_mul_pack (D : K → DiracMatrix) (M : K → K → DiracMatrix) :
    localSpin D * pack M = pack (fun a b => D a * M a b) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [localSpin,pack,mul_apply,of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro k _ h
    simp [Ne.symm h]
  simp

theorem local_inverse (m : ℝ) (hm : 0 < m) (p : K → DiracMomentum) :
    localSpin (fun a => freeDiracSymbol m (p a)) *
      localSpin (fun a => freeDiracPropagator m (p a)) = 1 := by
  conv_lhs => rhs; unfold localSpin
  rw [local_mul_pack]
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b
  · subst b
    simp [pack,freeDiracSymbol_mul_propagator hm,one_apply]
  simp [pack,h]

omit [DecidableEq K] in
theorem trace_pack (U V : K → K → DiracMatrix) :
    (pack U * pack V).trace = ∑ a, ∑ b, (U a b * V b a).trace := by
  simp only [trace,diag_apply,mul_apply,pack,of_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end UV.SoftMass.Torus
