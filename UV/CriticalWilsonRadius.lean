import UV.CriticalWilsonExponent

/-! A sample-dependent reciprocal projection radius simultaneously controls the derivative and heat terms at every charge in the shrinking interval. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable {ε ρ U K:ℝ} {t:DepthPoint} {X:Sample}

def radiusCost (K:ℝ):=1+80*K
def radiusAt (K U r α ε ρ:ℝ):=radiusCost K*U*r^power α ε ρ
def spendCost (K:ℝ):=1+(radiusCost K)^4

theorem radius_pos (k:0≤K) :1≤radiusCost K:=le_add_of_nonneg_right (by positivity)
theorem spend_pos (K:ℝ):0<spendCost K:=by unfold spendCost;positivity

theorem width_radius (t:DepthPoint) (k:0≤K) (a:1≤U):
    (B.σ t)⁻¹≤radiusAt K U t.val B.α ε ρ:=by
  have p:=t.property.1
  rw [B.width_eq,←rpow_neg p.le]
  apply (rpow_le_rpow_of_exponent_ge p t.property.2 (show power B.α ε ρ≤-(B.α/2)
    from min_le_left ..)).trans
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (radius_pos k) a)

theorem charge_radius (t:DepthPoint) (k:0≤K) (a:1≤U) {e:ℝ} (he:|e|≤K*t.val^ρ):
    |e| * (40*(U/t.val^ε)*ramp t.val (B.σ t)) ≤ radiusAt K U t.val B.α ε ρ:=by
  have p:=t.property.1
  have u:=zero_lt_one.trans_le a
  have z:0≤ramp t.val (B.σ t):=by unfold ramp;positivity
  apply (mul_le_mul_of_nonneg_right he (by positivity:0≤40*(U/t.val^ε)*ramp t.val (B.σ t))).trans
  have h:=mul_le_mul_of_nonneg_left (B.ramp_cost t ε ρ) (by positivity:0≤40*K*U)
  rw [div_eq_mul_inv] at h ⊢
  unfold radiusAt radiusCost
  linarith only [h,show 0≤U*t.val^power B.α ε ρ by positivity]

theorem charge_spending (t:DepthPoint) (a:1≤U) (K ε ρ:ℝ):
    spend (B.σ t) (radiusAt K U t.val B.α ε ρ)
      ≤ spendCost K*U^4*t.val^gain B.α ε ρ:=by
  have p:=t.property.1
  have d:(B.σ t)^6=t.val^(3*B.α):=by
    rw [B.width_eq,←rpow_mul_natCast p.le]
    push_cast
    congr 1;ring
  have h:(B.σ t)^12*(t.val^power B.α ε ρ) ^ (4:ℕ) =
      t.val^(6*B.α+4*power B.α ε ρ):=by
    rw [B.width_eq,←rpow_mul_natCast p.le,←rpow_mul_natCast p.le,←rpow_add p]
    push_cast
    congr 1;ring
  have x: (B.σ t)^6 ≤ U^4*t.val^gain B.α ε ρ:=by
    rw [d]
    exact (rpow_le_rpow_of_exponent_ge p t.property.2 (min_le_left ..)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ a))
  have y:=h.trans_le (rpow_le_rpow_of_exponent_ge p t.property.2 (min_le_right (3*B.α) _))
  unfold spend radiusAt spendCost
  rw [mul_pow,mul_pow]
  unfold gain at *
  linarith only [x,mul_le_mul_of_nonneg_left y (by positivity:0≤radiusCost K^4*U^4)]

end Chords
end UV.CriticalWilson
