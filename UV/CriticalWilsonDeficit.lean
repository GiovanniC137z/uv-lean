import UV.CriticalWilsonCompressCost
import UV.CriticalWilsonRank

/-! Four-dimensional loss estimate. A sample-dependent comparison radius is permissible because every step bounds the unrestricted determinant. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
local notation "V" => OSFourSpace
variable {σ:ℝ} (hs:0<σ)

def spend (σ S:ℝ):=σ^6+σ^12*S^4

theorem pay {T U K σ S q R:ℝ} (hT:0<T) (hU:0≤U) (hK:1≤K)
    (hs:0<σ) (h1:σ≤1) (hq:0≤q) (hr:R≤U*S^4+T*(σ^6)⁻¹+K)
    (a:((T/2)*(σ^6)⁻¹)^2≤(64*R+32+2*(2+K)^2)*(1+q)):
    (T/2)^2/(64*U+64*T+64*K+32+2*(2+K)^2) ≤ spend σ S * (1+q):=by
  have k:=zero_lt_one.trans_le hK
  have v:0≤spend σ S:=by unfold spend;positivity
  have l:σ^12≤spend σ S:=(pow_le_pow_of_le_one hs.le h1 (by decide:6≤12)).trans
    (le_add_of_nonneg_right (by positivity))
  have y:σ^6≤spend σ S:=le_add_of_nonneg_right (by positivity)
  have z:σ^12*S^4≤spend σ S:=le_add_of_nonneg_left (by positivity)
  let B:=64*U+64*T+64*K+32+2*(2+K)^2
  have X:(64*R+32+2*(2+K)^2)*σ^12≤B*spend σ S:=by
    apply (mul_le_mul_of_nonneg_right
      (show 64*R+32+2*(2+K)^2≤64*(U*S^4+T*(σ^6)⁻¹+K)+32+2*(2+K)^2 by linarith)
      (by positivity:0≤σ^12)).trans
    have e:T*(σ^6)⁻¹*σ^12=T*σ^6:=by field_simp
    unfold B
    linarith only [mul_le_mul_of_nonneg_left z hU,mul_le_mul_of_nonneg_left y hT.le,
      mul_le_mul_of_nonneg_left l k.le,l,mul_le_mul_of_nonneg_left l (sq_nonneg (2+K)),e]
  have h:=mul_le_mul_of_nonneg_right a (by positivity:0≤σ^12)
  rw [div_le_iff₀ (by positivity)]
  rw [show ((T/2)*(σ^6)⁻¹)^2*σ^12=(T/2)^2 by field_simp] at h
  unfold B at X
  linarith only [h,mul_le_mul_of_nonneg_right X (by positivity:0≤1+q)]

theorem radius {A T:ℝ} (hT:0<T) :
    ∃ B:ℝ,1≤B ∧ 4*A^2/B^2≤T/2:=by
  let B:=1+√(8*A^2/T)
  have b:1≤B:=le_add_of_nonneg_right (sqrt_nonneg _)
  have d:=zero_lt_one.trans_le b
  have g:8*A^2/T≤B^2:=(sq_sqrt (by positivity:0≤8*A^2/T)).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) 2)
  exact ⟨B,b,(div_le_iff₀ (by positivity)).mpr (by linarith only [(div_le_iff₀ hT).mp g])⟩


end UV.CriticalWilson
