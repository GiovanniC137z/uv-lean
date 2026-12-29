import UV.OpticalAngularVacuumDensity
import UV.OpticalAngularVacuumResults

/-! Parseval and the nonnegative double sum identify each evolved mass with a diagonal trace of the incoming density. In particular it does not depend on the choice of columns. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
open ContinuousLinearMap

variable {ρ:H→L[ℂ]H} {v w:ℕ→H}

omit [CompleteSpace H] [CompleteSpace X] in
theorem transported (f:H→L[ℂ]X) (a:Summable (fun i=>‖v i‖^2)):
    Summable (fun i=>‖f (v i)‖^2):=by
  refine (a.mul_left (‖f‖^2)).of_nonneg_of_le (fun _=>sq_nonneg _) (fun i=>?_)
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm _) _

theorem transported_diagonal (f:H→L[ℂ]X) {J:Type} (b:HilbertBasis J ℂ X)
    (a:Summable (fun i=>‖v i‖^2)) (r:Represents v ρ):
    (∑' i,‖f (v i)‖^2)=∑' j,⟪ρ (f.adjoint (b j)),f.adjoint (b j)⟫.re:=by
  let u:=fun i j=>‖⟪b j,f (v i)⟫‖^2
  have k:Summable (Function.uncurry u):=(summable_prod_of_nonneg
    (fun _=>sq_nonneg _)).mpr ⟨fun i=>(parseval b (f (v i))).summable,
      (transported f a).congr fun i=>(parseval b (f (v i))).tsum_eq.symm⟩
  calc
    _ = ∑' i,∑' j,u i j:=tsum_congr fun i=>(parseval b (f (v i))).tsum_eq.symm
    _ = ∑' j,∑' i,u i j:=k.tsum_comm.symm
    _ = _:=by
      refine tsum_congr fun j=>?_
      rw [←(r (f.adjoint (b j))).tsum_eq]
      exact tsum_congr fun i=>by unfold u;rw [adjoint_inner_right,norm_inner_symm]

theorem same_mass (f:H→L[ℂ]X) (a:Summable (fun i=>‖v i‖^2))
    (d:Summable (fun i=>‖w i‖^2)) (r:Represents v ρ) (q:Represents w ρ):
    (∑' i,‖f (v i)‖^2)=∑' i,‖f (w i)‖^2:=by
  obtain ⟨_,b,_⟩:=exists_hilbertBasis ℂ X
  exact (transported_diagonal f b a r).trans (transported_diagonal f b d q).symm

open UV.PauliFierz.Spectral
variable {D:Type} [AddCommGroup D] [Module ℂ D] {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}

theorem same_entry (c:Closed ι q) (s:ℝ) {T:ℝ} (p:0≤T) (f:H→L[ℂ]X)
    (a:Summable (fun i=>‖v i‖^2)) (d:Summable (fun i=>‖w i‖^2))
    (r:Represents v ρ) (k:Represents w ρ):
    (∑' i,⟪f (v i),evolve c s T (f (v i))⟫)=∑' i,⟪f (w i),evolve c s T (f (w i))⟫:=by
  let F: H→L[ℂ]X:=(heat c.R (T/2)).comp f
  have t {y:ℕ→H} (b:Summable (fun i=>‖y i‖^2)):
      (∑' i,⟪f (y i),evolve c s T (f (y i))⟫)=
        Complex.ofReal (exp (T*s)*∑' i,‖F (y i)‖^2):=by
    rw [←tsum_mul_left]
    refine Eq.trans ?_ (Complex.ofRealCLM.map_tsum ((transported F b).mul_left (exp (T*s)))).symm
    exact tsum_congr fun i=>time_square c s p _
  rw [t a,t d,same_mass F a d r k]

end UV.WilsonForm.AngularVacuum
