import UV.CriticalWilsonRapid

/-! A Maxwell test acts on the undamped transverse boundary coefficients. Arbitrary smooth test vectors are allowed. Transverse projection belongs to the random field. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.HeatLinkMaxwell UV.ContinueCurvatureModes UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace Classical
local notation "V" => OSFourSpace
variable (D:ChordFrame)
namespace Modes
open UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawIdentity
local notation "Slot" => ModeSlot 4
local notation "μ" => commonGaussian 4
variable {Y:Data} {k:MeanZeroMode}

def boundary (k:MeanZeroMode) (X:Sample):V:=
  (√2/‖D.mom k‖) • (ℝ ∙ D.mom k)ᗮ.starProjection (WithLp.toLp 2 (fun a=>X (slot k a)))

theorem boundary_polarization (k:MeanZeroMode) (u:UnitVector V) (X:Sample):
    FlatPhoton.raw D k u X=⟪u.val,boundary D k X⟫:=by
  rw [boundary,inner_smul_right,←Submodule.inner_starProjection_left_eq_right]
  simp only [FlatPhoton.raw,compressedGaussianPhoton,compressedMaxwellWeight,norm_one,
    PiLp.inner_apply,RCLike.inner_apply,conj_trivial,PiLp.toLp_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  ring

theorem boundary_axis (k:MeanZeroMode) (i:Fin 4) (X:Sample):
    FlatPhoton.raw D k (osAxis i) X=boundary D k X i:=by
  rw [boundary_polarization,axis_val]

theorem boundary_orthogonal (X:Sample):Transverse D (fun k=>boundary D k X):=by
  intro k
  change ⟪D.mom k,boundary D k X⟫=0
  let L:=ℝ ∙ D.mom k
  have h:=Lᗮ.starProjection_apply_mem (WithLp.toLp 2 (fun a=>X (slot k a)))
  rw [boundary,inner_smul_right,show ⟪D.mom k,Lᗮ.starProjection
    (WithLp.toLp 2 (fun a=>X (slot k a)))⟫=0 from h _ (Submodule.mem_span_singleton_self _),mul_zero]

def current (Y:Data) (i:Slot):ℝ:=
  if i.2.1=0 then (√2/‖D.mom i.1‖)*(((ℝ ∙ D.mom i.1)ᗮ.starProjection (Y i.1)) i.2.2)
  else 0

theorem current_pair (Y:Data) (X:Sample) (k:MeanZeroMode):
    (∑ j:Fin 2 × Fin 4,current D Y (k,j)*X (k,j))=⟪Y k,boundary D k X⟫:=by
  rw [boundary,inner_smul_right,←Submodule.inner_starProjection_left_eq_right]
  simp only [Fintype.sum_prod_type,current,ite_mul,zero_mul,Fin.sum_univ_two,if_true,one_ne_zero,
    if_false,Finset.sum_const_zero,add_zero,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,PiLp.toLp_apply,slot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Modes
end UV.CriticalWilson
