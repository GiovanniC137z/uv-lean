import UV.OpticalEndpointArbitraryNuclear
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Differentiate the ordinary determinant by locally uniform convergence of its finite sections. The resulting trace contains the full unperturbed inverse. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.ExpandedFredholm
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Polynomial
open scoped Polynomial
theorem identity_tangent {J:Type} [Fintype J] [DecidableEq J] (C:Matrix J J ℂ) :
    HasDerivAt (fun z:ℂ=>(1+z • C).det) C.trace 0 := by
  let P:=(1+(X:ℂ[X]) • C.map Polynomial.C).det
  have e (z:ℂ) : P.eval z=(1+z • C).det := by
    simp [P,eval_det,←Matrix.smul_eq_mul_diagonal]
  have h:=P.hasDerivAt (0:ℂ)
  rw [show P.derivative.eval 0=_ from Matrix.derivative_det_one_add_X_smul C] at h
  simpa only [←e] using h

namespace Terms
variable (A B:Terms H)
def D (z:ℂ) := (A.scaled z).det
def Dcut (s:Finset A.I) (z:ℂ) :=
  (1+Matrix.of (fun i j:s=> -⟪A.v i,z • A.u j⟫)).det

omit [CompleteSpace H] in
theorem derivative_cut (s:Finset A.I) :
    deriv (A.Dcut s) 0= -(∑ i∈s,⟪A.v i,A.u i⟫) := by
  let C:=Matrix.of (fun i j:s=> -⟪A.v i,A.u j⟫)
  have e:A.Dcut s=fun z:ℂ=>(1+z • C).det := by
    funext z
    unfold Dcut
    congr 2
    ext i j
    simp [C,inner_smul_right]
  rw [e,(identity_tangent C).deriv,Matrix.trace,←Finset.sum_coe_sort s]
  simp [C]

omit [CompleteSpace H] in
theorem derivative_zero : HasDerivAt A.D (-A.tr) 0 := by
  have t:TendstoLocallyUniformlyOn A.Dcut A.D atTop univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
      fun _ _ c=>nuclear_sections_uniform_on_compact _ _ A.cost c
  have h (s:Finset A.I) : DifferentiableOn ℂ (A.Dcut s) univ := by
    unfold Dcut
    simp_rw [nuclear_finite_section_eq]
    exact (Differentiable.fun_sum (fun i _=>(differentiable_id.pow i.card).mul_const _)).differentiableOn
  have l:=t.deriv (Eventually.of_forall h) isOpen_univ
  have g:Tendsto (fun s=>deriv (A.Dcut s) 0) atTop (𝓝 (deriv A.D 0)) :=
    l.tendsto_at (mem_univ 0)
  simp_rw [derivative_cut] at g
  have l':Tendsto (fun s:Finset A.I=>∑ i∈s,⟪A.v i,A.u i⟫) atTop (𝓝 A.tr):=A.trace_abs.of_norm.hasSum
  have e:deriv A.D 0= -A.tr:=tendsto_nhds_unique g l'.neg
  rw [←e]
  exact ((nuclear_det_differentiable A.v A.u A.cost) 0).hasDerivAt

theorem response (R:H→L[ℂ] H) (h:(1-A.op)*R=1) :
    HasDerivAt (fun z:ℂ=>(A.plus (B.scaled z)).det) (A.det*(-(B.left R).tr)) 0 := by
  simp_rw [change A B R h]
  exact (B.left R).derivative_zero.const_mul A.det

end Terms

end AllStrength

end UV.OpticalMoment
