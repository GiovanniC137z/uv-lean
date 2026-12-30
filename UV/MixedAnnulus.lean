import UV.MixedReturnUniform
import UV.AngularWedge

/-! The charged part stays in a fixed-cost annulus for either sign of the integer charge. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.MixedReturn

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

open UV.ChargedBridge UV.NeutralGaussian
variable {j : AngularCharge} (b : ChargedBasis j) {u v x : ℝ}

open UV.AngularWord
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

def scale (j : AngularCharge) := 2*stretch 2 (j:ℤ).natAbs

theorem scale_ge (j : AngularCharge) : 1 ≤ scale j := by
  unfold scale
  linarith [stretch_ge 2 (j:ℤ).natAbs]

theorem zone {a : ℝ} (ha : 0<a) (hx : x∈Ioc (scale j*a) (1/4)) :
    x∈Ioc (0:ℝ) (1/4) ∧ 1024*a^8 ≤ x^2 ∧ 2*a^8*loss j x ≤ 1/4 := by
  have hab : a<x := (le_mul_of_one_le_left ha.le (scale_ge j)).trans_lt hx.1
  have hx0 := ha.trans hab
  have hw := wedge (n:=2) (m:=(j:ℤ).natAbs) (x:=x)
    (show 2*a ∈ J from ⟨by positivity,by linarith [hx.2]⟩) (by rw [←mul_assoc,mul_comm _ 2];exact hx.1.le)
  have l := hw.1
  rw [mul_pow] at l
  norm_num at l
  let k : AngularCharge := ⟨|(j:ℤ)|,(abs_pos.mpr j.property).ne'⟩
  have hk : ((k:ℤ):ℝ)=((j:ℤ).natAbs:ℝ) := by
    change (↑|(j:ℤ)|:ℝ)=_
    simp
  have he : loss k x = loss j x := by
    change 16/x^2+256*(↑|(j:ℤ)|:ℝ)^2/x^8 = _
    rw [Int.cast_abs,sq_abs]
    rfl
  have h := loss_budget hx0 (by positivity : 0<(2*a)^8)
    (by rw [mul_pow]; linarith [show 0≤a^8 by positivity]) («J»:=k)
    (by rw [hk]; positivity) (by rw [hk];linarith [hw.2,Nat.cast_nonneg (α:=ℝ) (j:ℤ).natAbs])
  rw [he,mul_pow] at h
  refine ⟨⟨hx0,hx.2⟩,by linarith [show 0≤a^8 by positivity],?_⟩
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (by unfold loss; positivity)
  norm_num
  linarith [show 0≤a^8 by positivity]

end UV.MixedReturn
