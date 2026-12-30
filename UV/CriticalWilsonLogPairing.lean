import UV.CriticalWilsonLogSkew
import UV.HeatLinkPairedSpectrum

/-! The squared modulus of the regularized determinant equals the full Gram determinant. This comparison uses two copies of the entire operator, independently of a chiral splitting. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


open Matrix UV.HeatLinkDeterminant

theorem block {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℂ) (h : Mᴴ = -M) :
    (Matrix.fromBlocks 1 M M 1).det = ((‖regularizedDet M‖^2 : ℝ):ℂ) := by
  have c := congrArg Complex.re (congrArg Matrix.trace h)
  simp only [Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re,trace_neg,
    Complex.neg_re] at c
  have z : M.trace.re = 0 := by linarith
  have u : (1+M)ᴴ * (1+M) = 1-M*M := by
    rw [conjTranspose_add,conjTranspose_one,h]
    noncomm_ring
  rw [Matrix.det_fromBlocks_one₂₂,←u,det_mul,det_conjTranspose,regularizedDet,norm_mul,
    Complex.norm_exp,Complex.neg_re,z,neg_zero,Real.exp_zero,mul_one,Complex.sq_norm,
    ←Complex.mul_conj,mul_comm]
  rfl

variable [DecidableEq I] {a : HSKernel I}

omit [DecidableEq I] in
theorem Skew.skew_section (h : Skew a) (s : Finset I) : (hsSection s a)ᴴ = -hsSection s a := by
  ext i j
  exact congrArg (fun b : HSKernel I => b (i,j)) h.dag

omit [DecidableEq I] in
theorem schur_table (s : Finset I) (a : HSKernel I) :
    schurBetween (modeBasis I) (modeBasis I) s s (op a) = hsSection s a := by
  ext i j
  exact entry a i j

theorem Skew.vacuum (h : Skew a) :
    chiralVacuum (fun i => op a (modeBasis I i)) = ‖hsDet a‖^2 := by
  have e := (chiral_sections (modeBasis I) (modeBasis I) (op a)
    (columns a).summable).2.2.comp (tendsto_atTop_diagonal (α:=Finset I))
  have s : -(op a).adjoint = op a := neg_eq_iff_eq_neg.mpr h
  apply Complex.ofReal_injective
  apply tendsto_nhds_unique e
  apply ((hs_det_limit a).norm.pow 2).ofReal.congr
  intro S
  simp only [Function.comp_apply,s,schur_table]
  exact (block _ (h.skew_section S)).symm


end UV.CriticalWilson.LogDeficit
