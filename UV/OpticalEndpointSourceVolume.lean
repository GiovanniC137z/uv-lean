import UV.OpticalEndpointWeylResult
import UV.ContinueConstitutiveVolume

/-! The constitutive depth law in physical units. The same parameter is the Gaussian heat length and the normal Maxwell readout length. -/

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
open CircleClock RadialCut
open scoped NNReal

def constitutive : Model := {M with E:=Exponents.spinor,κ:=M.a^2,hk:=sq_pos_of_pos M.ha}

theorem heat_matches (r : ℝ) :
    M.constitutive.κ*M.constitutive.pulse r^2=M.constitutive.width r^2 := by
  rw [width,mul_pow,pulse]
  have h : M.constitutive.E.α/2=M.constitutive.E.γ := by
    change (2/3:ℝ)/2=1/3
    ring
  rw [h]
  rfl

theorem calibrated_powers :
    M.constitutive.E.b=1 ∧ M.constitutive.E.detPower=5/3 ∧
    M.constitutive.E.α=2/3 ∧ M.constitutive.E.γ=1/3 := by
  norm_num [constitutive,Exponents.detPower,Exponents.spinor]

theorem spatial_length (a : ℝ≥0→ℝ≥0) {L : ℝ≥0} (e : M.a=(L:ℝ))
    (hcal : a L=L) (hadd : ∀ s t, constitutiveBallVolume (a (s+t)) =
      constitutiveBallVolume (a s)+constitutiveBallVolume (a t))
    {s : ℝ≥0} (hs : 0<s) :
    M.constitutive.width ((s:ℝ)/M.a)=a s ∧
      M.constitutive.κ*M.constitutive.pulse ((s:ℝ)/M.a)^2=(a s:ℝ)^2 := by
  have hL : (0:ℝ)<L := e ▸ M.ha
  have ha:=constitutive_volume_law a (show 0<L from hL) hcal hadd s
  have h : (a s:ℝ)/(L:ℝ)=((s:ℝ)/(L:ℝ))^((1:ℝ)/3):=(constitutive_volume_exponents (a s).property hL hs ha).1
  have b : M.constitutive.width ((s:ℝ)/M.a)=a s := by
    change M.a*|(s:ℝ)/M.a|^((1:ℝ)/3)=_
    rw [e,abs_of_pos (div_pos hs hL),←h,mul_div_cancel₀ _ hL.ne']
  rw [M.heat_matches,b]
  exact ⟨rfl,rfl⟩

theorem constitutive_symbol {r : ℝ} (hr : 0<r) (x : Spatial) :
    M.constitutive.zoomSymbol M.constitutive.spinSeed r x =
      (M.g*exp (-(M.constitutive.width r)^2*‖x‖^2)) • x := by
  rw [M.constitutive.vector_symbol M.calibrated_powers.1 hr,M.heat_matches]
  rfl

end Model

end UV.OpticalMoment
