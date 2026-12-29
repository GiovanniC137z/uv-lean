import UV.HeatBulkUniformOperator

/-! The four real Maxwell coordinates of one signed frequency form a linear isometric copy of the sector plane. -/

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

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
open scoped Classical
variable (k:MeanZeroMode) (v:V)

def leg (k:MeanZeroMode) (i:Fin 4):Key:=(k,0,i)
def mask (k:MeanZeroMode):Finset Key:=Finset.univ.image (leg k)
def data (v:V):Sample:=fun i=>v i.2.2
def wire (k:MeanZeroMode):V→ₗ[ℝ]Input where
  toFun v:=trunc (mask k) (data v)
  map_add' x y:=by
    apply Subtype.ext
    funext i
    simp only [trunc_val,lp.coeFn_add,Pi.add_apply,data,PiLp.add_apply]
    split <;> simp
  map_smul' t x:=by
    apply Subtype.ext
    funext i
    simp only [trunc_val,lp.coeFn_smul,Pi.smul_apply,data,PiLp.smul_apply,RingHom.id_apply]
    split <;> simp

theorem mem_mask (j:Key):j∈mask k ↔ j.1=k ∧ j.2.1=0:=by
  rcases j with ⟨l,b,i⟩
  simp [mask,leg,eq_comm]

theorem wire_read (j:Key):wire k v j=if j.1=k ∧ j.2.1=0 then v j.2.2 else 0:=by
  change trunc _ _ j=_
  simp only [trunc_val,mem_mask,data]

theorem wire_sq :‖wire k v‖^2=‖v‖^2:=by
  change ‖trunc (mask k) (data v)‖^2=_
  rw [trunc_norm,SlabPhoton.cost,mask,Finset.sum_image,EuclideanSpace.norm_sq_eq]
  · simp [leg,data]
  intro i _ j _ h
  exact congrArg (fun i:Key=>i.2.2) h

theorem wire_norm :‖wire k v‖=‖v‖:=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (wire_sq k v)

end Volume
end UV.HeatBulk
