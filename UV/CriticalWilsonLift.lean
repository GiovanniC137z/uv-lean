import UV.CriticalWilsonCurrent

/-! Invert the standing-wave normalization on the transverse subspace. The score of the translated Gaussian acts on the same boundary modes with the inverse covariance. -/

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
variable {D}

def lift (D:ChordFrame) (Y:Data) (i:Slot):ℝ:=
  if i.2.1=0 then ‖D.mom i.1‖/√2*Y i.1 i.2.2 else 0

def dual (D:ChordFrame) (Y:Data) (k:MeanZeroMode):V:=(‖D.mom k‖^2/2) • Y k

theorem Rapid.lift_ok (h:Rapid D Y):Tame (lift D Y):=by
  obtain ⟨C,c,u⟩:=h 1
  refine ⟨C/√2,by positivity,fun i=>?_⟩
  have p:=rawRegularization_nonneg i.1
  rw [lift]
  split
  · rw [abs_mul,abs_of_nonneg (show 0≤‖D.mom i.1‖/√2 by positivity),div_mul_eq_mul_div,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by simpa only [pow_one] using u i.1 i.2.2) (sqrt_nonneg _)
  rw [abs_zero];positivity

theorem Rapid.dual_ok (h:Rapid D Y):Rapid D (dual D Y):=by
  intro n
  obtain ⟨C,c,u⟩:=h (n+2)
  refine ⟨C/2,by positivity,fun k i=>?_⟩
  rw [dual,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity)]
  apply le_trans _ (show ‖D.mom k‖^(n+2)*|Y k i|/2≤C/2*rawRegularization k by
    rw [div_mul_eq_mul_div];exact div_le_div_of_nonneg_right (u k i) zero_le_two)
  rw [pow_add]
  exact le_of_eq (by ring)

theorem Transverse.project (a:Transverse D Y) (k:MeanZeroMode):
    (ℝ ∙ D.mom k)ᗮ.starProjection (Y k)=Y k:=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (a k))

theorem Transverse.lift_current (a:Transverse D Y):lift D Y=current D (dual D Y):=by
  funext i
  have p:=gap_pos D i.1
  rw [lift,current,dual,map_smul,a.project,PiLp.smul_apply,smul_eq_mul]
  split
  · field_simp
    nlinarith only [congrArg (fun x=>x*Y i.1 i.2.2) (Real.sq_sqrt (show (0:ℝ)≤2 by norm_num))]
  rfl

theorem Transverse.lift_boundary (a:Transverse D Y) (k:MeanZeroMode):
    boundary D k (lift D Y)=Y k:=by
  have p:=gap_pos D k
  have e:WithLp.toLp 2 (fun i=>lift D Y (slot k i))=(‖D.mom k‖/√2) • Y k:=by
    ext i
    simp [lift,slot]
  rw [boundary,e,map_smul,a.project,smul_smul,show √2/‖D.mom k‖*(‖D.mom k‖/√2)=1 by
    field_simp,one_smul]

end Modes
end UV.CriticalWilson
