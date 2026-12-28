import UV.ZeroShellInvariant
import UV.ZeroShellSupport
import UV.ZeroShellGroup
import UV.ZeroMassCluster
import UV.ZeroMassBudget
import UV.ZeroShellLaw

/-! Induce the representation directly from the prepared interacting graph, for all masses, all normalized channels and every nonnegative coupling. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass
open scoped InnerProductSpace

theorem jacobi_linear (J : RestChart)
    (a : ∀ n,Fin (n+1) → Fin (n+1) → ℝ)
    (h : ∀ n (k : Relative n) i,J n k i = ∑ j,a n i j • k j) : Jacobi J := by
  intro n R k
  funext i
  simp only [Function.comp_apply,h,map_sum,map_smul]

def proper (A : W ≃L[ℝ] W)
    (hp : ∀ x y,form (A x) (A y)=form x y)
    (ht : ∀ x, Future (A x) ↔ Future x)
    (hd : LinearMap.det (A : W →ₗ[ℝ] W)=1) : Lorentz :=
  ⟨A,hp,ht,unit_det_haar _ (by rw [hd,abs_one])⟩

variable {m L g : ℝ} {c : ℕ → ℂ} {J : RestChart}
  (hJ : Jacobi J) (hm : 0<m) (hg : 0≤g) (hL : 0<L)
  (hc : HasSum (fun n => ‖c n‖^2) 1)

include hJ

theorem prepared_representation :
    let χ := prepared hL hc
    let D := interacting J hm χ hg
    ‖χ‖=1 ∧ D.scalarSpin ∧
    (∀ a A,Function.Bijective (D.act a A)) ∧
    (∀ f,D.act 0 standard f=f) ∧
    (∀ a b A B f,D.act a A (D.act b B f)=D.act (a+A.L b) (A.after B) f) ∧
    (∀ {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
      (a : Z → W) (A : Z → Lorentz),Continuous a →
      Continuous (fun p : Z × W => (A p.1).back.L p.2) →
      ∀ f : Z → Packets,Continuous f → Continuous (fun z => D.act (a z) (A z) (f z))) ∧
    (∀ k : W → ℂ,Integrable k → Kills (4*m^2) k →
      ∀ f h : Packets,(∫ a,k a*⟪h,D.act a standard f⟫_ℂ)=0) := by
  intro χ D
  have hr : D.scalarSpin := spin_resolvent hJ hm hg (prepared_rot hL hc)
  refine ⟨prepared_unit hL hc,hr,?_,D.identity,D.poincare hr,?_,fun _ hi hk => D.future_joint hi hk⟩
  · intro a A
    exact ⟨(D.act a A).injective,fun f => ⟨_,D.forwards hr a A f⟩⟩
  intro Z _ _ a A ha hA f hf
  exact D.strong_action a A ha hA hf

end UV.MassShell