import UV.CriticalWilsonLogSkew
import UV.HeatLinkPairedSpectrum

/-! For any complete complex basis the squared column norms add to the original Hilbert–Schmidt norm squared. The singular basis requires no extra summability assumption. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


open private UV.SectorPlane.SlabKernel.basis_norm_squares from UV.ContinueTwoBandFourierRankOne

theorem basis_sq {J : Type} (d : HilbertBasis J ℂ (H I)) (a : HSKernel I) :
    HasSum (fun j => ‖op a (d j)‖^2) (‖a‖^2) := by
  let u := fun p : I × J => ‖⟪modeBasis I p.1,op a (d p.2)⟫‖^2
  have r (i : I) : HasSum (fun j => u (i,j)) (‖op (dagger a) (modeBasis I i)‖^2) := by
    rw [dagger_op]
    apply (UV.SectorPlane.SlabKernel.basis_norm_squares d ((op a).adjoint (modeBasis I i))).congr_fun
    intro j
    dsimp only [u]
    rw [ContinuousLinearMap.adjoint_inner_right,norm_inner_symm]
  have b := columns (dagger a)
  rw [dagger_norm] at b
  have v : Summable u := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun i => (r i).summable,?_⟩
    exact b.summable.congr (fun i => (r i).tsum_eq.symm)
  have g (j : J) : HasSum (fun i => u (i,j)) (‖op a (d j)‖^2) :=
    UV.SectorPlane.SlabKernel.basis_norm_squares (modeBasis I) (op a (d j))
  have y : HasSum (fun j => ∑' i,u (i,j)) (‖a‖^2) := by
    apply v.prod_symm.prod.hasSum_iff.mpr
    exact v.prod_symm.tsum_prod.symm.trans (((Equiv.prodComm J I).tsum_eq u).trans
      (v.tsum_prod.trans ((tsum_congr (fun i => (r i).tsum_eq)).trans b.tsum_eq)))
  exact y.congr_fun (fun j => (g j).tsum_eq.symm)


end UV.CriticalWilson.LogDeficit
