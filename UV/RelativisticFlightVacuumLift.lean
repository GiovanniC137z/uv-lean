import UV.RelativisticFlightVacuumNeutral
import UV.RelativisticFlightVacuumEvolution
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! A symmetric projection on the algebraic core lifts in both the ambient and the closed form norms. The lifts intertwine the inclusion and its adjoint, hence commute with the transfer. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}
open UV.PauliFierz.Spectral ContinuousLinearMap
variable (c:Closed ι q)

theorem lift_cut (T:D→ₗ[ℂ] D) (d:∀ x,T (T x)=T x)
    (b:∀ x y,⟪ι (T x),ι y⟫=⟪ι x,ι (T y)⟫):
    ∃ P:X→L[ℂ]X,IsSelfAdjoint P ∧ IsIdempotentElem P ∧ ∀ x,P (ι x)=ι (T x):=by
  let N:=LinearMap.range (ι.comp T)
  refine ⟨N.topologicalClosure.starProjection,isSelfAdjoint_starProjection _,
    Submodule.isIdempotentElem_starProjection _,fun x=>?_⟩
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact N.le_topologicalClosure ⟨x,rfl⟩
  rw [Submodule.orthogonal_closure,Submodule.mem_orthogonal]
  rintro _ ⟨y,rfl⟩
  change ⟪ι (T y),ι x-ι (T x)⟫=0
  rw [inner_sub_right,b,b y (T x),d,sub_self]

theorem inverse_reduces {P:X→L[ℂ]X} {Q:c.Y→L[ℂ]c.Y}
    (a:IsSelfAdjoint P) (b:IsSelfAdjoint Q)
    (u:∀ x,c.j (Q (c.z x))=P (ι x)):Commute c.R P:=by
  have f:c.j.comp Q=P.comp c.j:=by
    apply ContinuousLinearMap.ext
    intro v
    refine c.dense.induction_on v (isClosed_eq (c.j.comp Q).continuous (P.comp c.j).continuous) ?_
    intro x
    rw [comp_apply,comp_apply,c.test,u]
  have g:=congrArg (adjoint (𝕜:=ℂ)) f
  rw [adjoint_comp,adjoint_comp,b.adjoint_eq,a.adjoint_eq] at g
  change c.j.comp ((adjoint c.j).comp P)=(P.comp c.j).comp (adjoint c.j)
  rw [←g,←f]
  rfl

theorem preserving_transfer (T:D→ₗ[ℂ] D) (d:∀ x,T (T x)=T x)
    (b:∀ x y,⟪ι (T x),ι y⟫=⟪ι x,ι (T y)⟫)
    (a:Lowest.Preserves T q):
    ∃ P:X→L[ℂ]X,IsSelfAdjoint P ∧ IsIdempotentElem P ∧ (∀ x,P (ι x)=ι (T x)) ∧
      ∀ B t:ℝ,Commute (evolve c B t) P:=by
  obtain ⟨P,p,i,r⟩:=lift_cut T d b
  obtain ⟨Q,s,_,w⟩:=lift_cut (ι:=c.z) T d (fun x y=>by rw [c.law,c.law,a])
  have h:=inverse_reduces c p s (fun x=>by rw [w,c.test,r])
  refine ⟨P,p,i,r,fun B t=>?_⟩
  have k:Commute (heat c.R t) P:=h.cfc_real _
  change (exp (t*B) • heat c.R t)*P=P*(exp (t*B) • heat c.R t)
  rw [smul_mul_assoc,mul_smul_comm,k.eq]

end UV.WilsonForm.FlightVacuum
