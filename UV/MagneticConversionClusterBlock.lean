import UV.MagneticConversionClusterIncidence
import UV.MagneticConversionClusterAnchor

/-! One finite normal cumulant block. Its first vertex is fixed at zero. All actual adjacent incidences, including both legs of a contact, use the same sample there. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

structure Block where
  n:ℕ
  valence:Fin (n+1)→ℕ
  leg:∀ i,Fin (valence i)→Leg

namespace Block
variable (B:Block) (P:Depth)

abbrev Site:=Fin (B.n+1)
abbrev Slot:=Σ i:B.Site,Fin (B.valence i)
abbrev Pos:=Fin B.n→S

def slot (j:B.Slot):Leg:=B.leg j.1 j.2

def vertex (i:B.Site) (p:B.Slot→S) (y:Sample B.Site):ℂ:=
  ∏ j:Fin (B.valence i),(P.attenuation (B.leg i j).d ‖p ⟨i,j⟩‖ (y i):ℂ)

def boostedVertex (N:ℕ) (i:B.Site) (p:B.Slot→S) (y:Sample B.Site):ℂ:=
  ∏ j:Fin (B.valence i),(P.boosted N (B.leg i j).d ‖p ⟨i,j⟩‖ (y i):ℂ)

theorem boosted_local (N:ℕ) (p:B.Slot→S):respects id (fun i=>B.boostedVertex P N i p):=by
  intro i x y e
  simp only [boostedVertex,e i rfl]

theorem boosted_tameness (N:ℕ) (i:B.Site):Tame (B.boostedVertex P N i):=by
  unfold boostedVertex
  apply tame_prod
  intro j
  exact (boosted_tame P (B.leg i j).pos N i).pre (fun p:B.Slot→S=>p ⟨i,j⟩)

theorem remove_boost (N:ℕ) (p:B.Slot→S) (A:Cov B.Site):
    linked A (fun i=>B.vertex P i p)=
      (∏ j:B.Slot,(weight N ‖p j‖:ℂ))*linked A (fun i=>B.boostedVertex P N i p):=by
  let c:=fun i:B.Site=>∏ j:Fin (B.valence i),(weight N ‖p ⟨i,j⟩‖:ℂ)
  have e:(fun i=>B.vertex P i p)=(fun i y=>c i*B.boostedVertex P N i p y):=by
    funext i y
    unfold c boostedVertex vertex
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [Depth.boosted,weight,←Complex.ofReal_mul,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  rw [e,linked_scale,Fintype.prod_sigma]

def phaseProduct (p:B.Slot→S) (x:B.Pos):ℂ:=
  ∏ j:B.Slot,(B.slot j).factor (p j) (anchor x j.1)

def kernel (F:Field) (t:B.Site→ℝ) (p:B.Slot→S) (x:B.Pos):ℂ:=
  B.phaseProduct p x*fieldLinks F t (anchor x) (fun i=>B.vertex P i p)

def amplitude (F:Field) (t:B.Site→ℝ) (p:B.Slot→S):ℂ:=
  ∫ x,B.kernel P F t p x

end Block


end Cluster
end UV.Conversion
