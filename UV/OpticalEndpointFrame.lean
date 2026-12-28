import UV.OpticalEndpointDilation
import UV.PairDiracRepairEntries

/-! Spin frames for the two-band system on the spatial plane. A unit vector is fixed even at zero momentum. Only the coefficient multiplying that frame vanishes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.FixedShell UV.FurtherOptical
open scoped Matrix Matrix.Norms.L2Operator

namespace Clifford

def bearing (x : Spatial) : UnitVector Spatial :=
  if h : x=0 then ⟨EuclideanSpace.single 0 1,by simp⟩
  else ⟨‖x‖⁻¹ • x,by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem polar (x : Spatial) : ‖x‖ • (bearing x).val=x := by
  by_cases h : x=0
  · simp [h]
  · simp [bearing,h,smul_smul]

theorem alpha_mul (r : ℝ) (x : Spatial) : alpha (r • x)=(r:ℂ) • alpha x := by
  have e : slabVector (r • x)=r • slabVector x := by
    ext i
    cases i using Fin.cases <;> simp [slabVector]
  rw [alpha,alpha,e,diracSlash_real_smul]

def alphaMap : Spatial →L[ℝ] Spin where
  toFun:=alpha
  map_add' x y:=by
    have e : slabVector (x+y)=slabVector x+slabVector y := by
      ext i
      cases i using Fin.cases <;> simp [slabVector]
    rw [alpha,alpha,alpha,e,diracSlash_add]
  map_smul' r x:=by rw [alpha_mul];simp
  cont:=alpha_cont

def spinEntry (i j : Slot) : Spatial →L[ℝ] ℂ :=
  ((readSpin i j).restrictScalars ℝ).comp alphaMap

theorem spinEntry_apply (i j : Slot) (x : Spatial) : spinEntry i j x=alpha x i j := rfl

def U (x : Spatial) := alpha (bearing x).val

theorem U_unit (x : Spatial) : ‖U x‖=1 := (alpha_norm _).trans (bearing x).property
theorem U_adj (x : Spatial) : (U x)ᴴ=U x := slash_adjoint _
theorem U_sq (x : Spatial) : U x*U x=1 := by
  have b : ‖slabVector (bearing x).val‖=1 :=
    (clifford_norm _).symm.trans (U_unit x)
  unfold U alpha
  simp [diracSlash_sq,b]

theorem optical_spin {cal : Bool} (M : Model cal) (hb : M.E.b=1) {r : ℝ} (hr : 0<r) (x : Spatial) :
    alpha (M.zoomSymbol M.spinSeed r x)=(M.symbol r x:ℂ) • U x := by
  rw [M.vector_symbol hb hr,alpha_mul,Model.symbol,hb,pow_one,U]
  have h : (‖x‖:ℂ) • alpha (bearing x).val=alpha x := by rw [←alpha_mul,polar]
  rw [show M.g*‖x‖*exp (-(M.κ*M.pulse r^2)*‖x‖^2)=M.g*exp (-(M.κ*M.pulse r^2)*‖x‖^2)*‖x‖ by ring,
    Complex.ofReal_mul _ ‖x‖,mul_smul,h]

end Clifford

end UV.OpticalMoment
