import UV.ZeroSpectralRotation
import UV.CliffordLateTraceIdentities

/-! The free resolvent as a shifted and scaled unitary. The
momentum map can include a fixed spin-structure translation. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000

def cayley (m : ℝ) (q : DiracMomentum) : DiracMatrix :=
  (2*(m:ℂ)) • freeDiracPropagator m q - 1

theorem symbol_pair (m : ℝ) (q : DiracMomentum) :
    (freeDiracSymbol m q)ᴴ + freeDiracSymbol m q = (2*(m:ℂ)) • (1:DiracMatrix) := by
  simp only [freeDiracSymbol,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Complex.star_def,Complex.conj_I,Complex.conj_ofReal,
    diracSlash_conjTranspose,neg_smul,two_mul,add_smul]
  abel

variable {m : ℝ} (hm : 0 < m)

include hm in
theorem cayley_unitary (q : DiracMomentum) : (cayley m q)ᴴ * cayley m q = 1 := by
  let A := freeDiracSymbol m q
  let R := freeDiracPropagator m q
  have hA : A * R = 1 := freeDiracSymbol_mul_propagator hm q
  have hR : Rᴴ * Aᴴ = 1 := by rw [←Matrix.conjTranspose_mul,hA,Matrix.conjTranspose_one]
  have h : cayley m q = Aᴴ * R := by
    have hs : Aᴴ + A = (2*(m:ℂ)) • (1:DiracMatrix) := symbol_pair m q
    have he := congrArg (fun X => X * R) hs
    simp only [add_mul,hA,smul_mul_assoc,one_mul] at he
    exact (eq_sub_iff_add_eq.mpr he).symm
  have hc : A * Aᴴ = Aᴴ * A := by
    have hs : Aᴴ = (2*(m:ℂ)) • (1:DiracMatrix) - A := eq_sub_iff_add_eq.mpr (symbol_pair m q)
    rw [hs,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
  rw [h,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,←Matrix.mul_assoc A,hc,Matrix.mul_assoc Aᴴ,hA,mul_one,hR]

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (d : HilbertBasis (Fin 4 × I) ℂ H) (p : I → DiracMomentum)

def turn := rotation d (fun k => cayley m (p k)) (fun k => cayley_unitary hm (p k))

def free :
    H →L[ℂ] H :=
  (2*(m:ℂ))⁻¹ • ((1 : H →L[ℂ] H) + (turn hm d p).toContinuousLinearEquiv.toContinuousLinearMap)

theorem free_vector (k : I) (v : Fin 4 → ℂ) :
    free hm d p (vector d k v) = vector d k (freeDiracPropagator m (p k) *ᵥ v) := by
  let U := freeDiracPropagator m (p k) *ᵥ v
  change (2*(m:ℂ))⁻¹ • (vector d k v + turn hm d p (vector d k v)) = vector d k U
  have he : turn hm d p (vector d k v) = vector d k ((2*(m:ℂ)) • U - v) := by
    rw [turn,rotation_vector,cayley,sub_mulVec,smul_mulVec,one_mulVec]
  have hv : vector d k ((2*(m:ℂ)) • U - v) =
      (2*(m:ℂ)) • vector d k U - vector d k v := by
    simp only [vector,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,smul_smul,Finset.smul_sum,
      Finset.sum_sub_distrib]
  rw [he,hv,add_comm,sub_add_cancel,inv_smul_smul₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (Complex.ofReal_ne_zero.mpr hm.ne'))]

theorem free_eigen (k : I) (v : Fin 4 → ℂ) {t : ℂ} (ht : t ≠ 0)
    (h : freeDiracSymbol m (p k) *ᵥ v = t • v) :
    free hm d p (vector d k v) = t⁻¹ • vector d k v := by
  have he : freeDiracPropagator m (p k) *ᵥ v = t⁻¹ • v := by
    have hz : t • (freeDiracPropagator m (p k) *ᵥ v) = v := by
      rw [←mulVec_smul,←h,mulVec_mulVec,freeDiracPropagator_mul_symbol hm,one_mulVec]
    exact (inv_smul_smul₀ ht _).symm.trans (congrArg (t⁻¹ • ·) hz)
  rw [free_vector,he]
  simp only [vector,Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

end UV.RelativeSpectrum