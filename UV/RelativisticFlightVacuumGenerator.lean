import UV.RelativisticFlightVacuumEvolution
import UV.PauliFierzCommute
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! The negative generator of the transfer is exactly the unshifted Hamiltonian, including equality of the two graph domains. The right derivative is taken strongly at the origin. -/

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

variable (b:ℝ)

theorem evolve_swap (x y:X) (t:ℝ):
    ⟪evolve c b t x,y⟫=⟪x,evolve c b t y⟫:=by
  simp only [evolve,smul_apply,←Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]
  rw [←adjoint_inner_right,(heat_sa c.R t).adjoint_eq]

theorem evolve_graph {x y:X} (h:c.graph b x y) (t:ℝ):
    c.graph b (evolve c b t x) (evolve c b t y):=by
  change c.R (y+b • x)=x at h
  rw [Closed.graph,←(evolve c b t).map_smul_of_tower,←map_add,evolve,smul_apply,c.R.map_smul_of_tower,heat_commute c.symmetric,h,smul_apply]

variable (a:Trial ι q)
include a
theorem strong_equation {x y:X} (h:c.graph b x y) {t:ℝ} (k:0<t):
    HasDerivAt (fun r=>evolve c b r x) (-evolve c b t y) t:=by
  change c.R (y+b • x)=x at h
  have j:=heat_derivative c.symmetric (y+b • x) c.positive (c.dense_R a) k
  rw [h,map_add,(heat c.R t).map_smul_of_tower] at j
  have l:=(((hasDerivAt_id' t).mul_const b).exp.smul j)
  rw [one_mul,mul_smul,smul_neg,smul_add,neg_add,neg_add_cancel_right] at l
  exact l

theorem initial_derivative {x y:X} (h:c.graph b x y):
    HasDerivWithinAt (fun r=>evolve c b r x) (-y) (Ici 0) 0:=by
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioi 0)
    (fun t k=>(strong_equation c b a h k).differentiableAt.differentiableWithinAt)
    ((evolve_continuous c b a x 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
  have k:=((evolve_continuous c b a y 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto.neg
  rw [start,one_apply] at k
  exact k.congr' (eventually_mem_nhdsWithin.mono fun _ t=>(strong_equation c b a h t).deriv.symm)

theorem generator_iff (x y:X):
    c.graph b x y ↔ HasDerivWithinAt (fun r=>evolve c b r x) (-y) (Ici 0) 0:=by
  refine ⟨initial_derivative c b a,fun d=>(c.adjoint_graph b _ _).mp ?_⟩
  intro z w u
  have h:HasDerivWithinAt (fun _:ℝ=>z) 0 (Ici 0) 0:=(hasDerivAt_const _ _).hasDerivWithinAt
  have k:HasDerivWithinAt (fun _:ℝ=>x) 0 (Ici 0) 0:=(hasDerivAt_const _ _).hasDerivWithinAt
  have p:=(d.inner ℂ h).derivWithin (uniqueDiffWithinAt_Ici _)
  have v:=(k.inner ℂ (initial_derivative c b a u)).derivWithin (uniqueDiffWithinAt_Ici _)
  simp only [inner_zero_right,inner_zero_left,inner_neg_left,inner_neg_right,zero_add,
    add_zero,evolve_swap] at p v
  exact neg_injective (v.symm.trans p)

end UV.WilsonForm.FlightVacuum
