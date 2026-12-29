import UV.HeatBulkAgreement
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! A countable collection of compact-open jet data and real tail bounds detects convergence in the true Schwartz topology. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
open scoped BoundedContinuousFunction
namespace Agreement
variable {D P:Law} {Y:State D Tests} {Z:State P Tests}
set_option synthInstance.maxHeartbeats 150000

abbrev Jet (n:ℕ):=V[×n]→L[ℝ] ℝ
theorem jet_finite (n:ℕ):FiniteDimensional ℝ (Jet n):=by
  let b:Module.Basis (Fin 4) ℝ V:=(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A:Jet n→ₗ[ℝ] ((Fin n→Fin 4)→ℝ):=
    ⟨⟨fun u v=>u (fun i=>b (v i)),fun _ _=>rfl⟩,fun _ _=>rfl⟩
  refine FiniteDimensional.of_injective A fun f g e=>?_
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  exact Module.Basis.ext_multilinear (fun _=>b) (fun v=>congrFun e v)

abbrev Record:=∀ (_ n:ℕ),C(V,Jet n)×ℝ
theorem record_countable:SecondCountableTopology Record:=by
  letI (n:ℕ):FiniteDimensional ℝ (Jet n):=jet_finite n
  unfold Record
  infer_instance

def jet (k n:ℕ) (f:Scalar):C(V,Jet n):=
  ⟨fun x=>‖x‖^k • iteratedFDeriv ℝ n f x,(continuous_norm.pow _).smul
    ((f.smooth n).continuous_iteratedFDeriv (m:=n) (by norm_cast))⟩
def note (f:Scalar):Record:=fun k n=>(jet k n f,SchwartzMap.seminorm ℝ (k+1) n f)

theorem jet_distance (k n:ℕ) (f g:Scalar) (x:V):
    dist (jet k n g x) (jet k n f x)=‖x‖^k*‖iteratedFDeriv ℝ n (⇑(f-g)) x‖:=by
  rw [dist_comm,dist_eq_norm]
  change ‖‖x‖^k • iteratedFDeriv ℝ n f x - ‖x‖^k • iteratedFDeriv ℝ n g x‖=
    ‖x‖^k*‖iteratedFDeriv ℝ n (⇑f + -⇑g) x‖
  rw [iteratedFDeriv_add_apply (i:=n) (f:=⇑f) (g:= -⇑g) (f.smooth n).contDiffAt
    (g.smooth n).neg.contDiffAt,
    iteratedFDeriv_neg_apply,←sub_eq_add_neg,←smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)]

end Agreement
end Volume
end UV.HeatBulk
