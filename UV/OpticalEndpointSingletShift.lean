import UV.OpticalEndpointSingletAction
import UV.OpticalEndpointSourceDisplacement

/-! On the actual three-coordinate displacement, choosing a scalar endpoint translates the spin symbol. All Wilson unit directions survive unchanged. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open UV.FixedShell
variable {n d : ℕ}

theorem chord_product (x y : Spatial) (z : Fin 3→ℝ) :
    displacementEnd (x+y) z=displacementEnd x z*displacementEnd y z := by
  unfold displacementEnd
  simp only [PiLp.add_apply,UV.opening_fourier_wave_add,Finset.prod_mul_distrib]

theorem chord_sum (p : Fin n→Spatial) (s : Finset (Fin n)) (z : Fin 3→ℝ) :
    (∏ i∈s,displacementEnd (p i) z)=displacementEnd (∑ i∈s,p i) z := by
  induction s using Finset.induction_on with
  | empty=>simp [displacementEnd,UV.openingFourierWave]
  | @insert i s hi ih=>rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,chord_product]

theorem chord_choices (p : Fin n→Spatial) (v w : Fin n→ℂ) (x : Spatial) (z : Fin 3→ℝ) :
    displacementEnd x z*(∏ i,(v i*displacementEnd (p i) z+w i))=
      ∑ s∈(Finset.univ : Finset (Fin n)).powerset,
        ((∏ i∈s,v i)*(∏ i∈Finset.univ \ s,w i))*displacementEnd (x+∑ i∈s,p i) z := by
  rw [Singlet.endpoint_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _=>?_
  rw [Finset.prod_mul_distrib,chord_sum,chord_product]
  ring

theorem translated_mark {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Spatial→E) (u : Directions d) (x y : Spatial) :
    FixedShell.mark (fun k=>F (k+y)) u x=FixedShell.mark F u (x+y) := by
  rw [FixedShell.mark,FixedShell.mark,iteratedFDeriv_comp_add_right]

theorem spin_at_choice {r : ℝ} (hr : 0<r) (p : Fin n→Spatial) (s : Finset (Fin n))
    (x : Spatial) :
    let y:=x+∑ i∈s,p i
    M.constitutive.zoomSymbol M.constitutive.spinSeed r y=
      (M.g*(∫ z,displacementEnd x z*(∏ i∈s,displacementEnd (p i) z)
        ∂displacementLaw (M.constitutive.width r)).re) • y := by
  intro y
  simp_rw [chord_sum,←chord_product]
  exact M.displacement_spin hr y

end Model

end UV.OpticalMoment
