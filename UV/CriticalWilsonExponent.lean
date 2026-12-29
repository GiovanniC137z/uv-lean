import UV.CriticalWilsonEnvelope

/-! The decisive power in the charge window. The Maxwell contribution retains the factor |e|. The heat-kernel contribution costs only σ⁻¹. -/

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

def power (α ε ρ:ℝ):=min (-(α/2)) (min (ρ-ε-1) (ρ-ε+(α/2-3)/2))
def gain (α ε ρ:ℝ):=min (3*α) (6*α+4*power α ε ρ)

theorem gain_pos (a:0≤ρ) (he:0<ε) (l:ε<B.α) (h:0<7*B.α-6+4*ρ-4*ε):
    0<gain B.α ε ρ:=by
  have d:0<6*B.α-4+4*ρ-4*ε:=by
    rcases le_total B.α 2 with j|j <;> linarith
  apply lt_min (by linarith)
  unfold power
  rcases min_choice (-(B.α/2)) (min (ρ-ε-1) (ρ-ε+(B.α/2-3)/2)) with g|g
  · rw [g];linarith
  rw [g]
  rcases min_choice (ρ-ε-1) (ρ-ε+(B.α/2-3)/2) with j|j <;> rw [j] <;> linarith

theorem feasible (a:0≤ρ) (h:0<7*B.α-6+4*ρ):
    ∃ ε:ℝ,0<ε ∧ 0<gain B.α ε ρ:=by
  obtain ⟨ε,p,d⟩:=exists_between (lt_min B.hα (show 0<(7*B.α-6+4*ρ)/4 by linarith))
  exact ⟨ε,p,B.gain_pos a p (lt_min_iff.mp d).1 (by linarith [(lt_min_iff.mp d).2])⟩

theorem ramp_width (t:DepthPoint):
    ramp t.val (B.σ t)=1/t.val+t.val^((B.α/2-3)/2):=by
  have p:=t.property.1
  rw [ramp,B.width_eq,Real.sqrt_eq_rpow,show t.val^3=t.val^(3:ℝ) by norm_num,
    ←rpow_sub p,←rpow_mul p.le]
  congr 2
  ring

theorem ramp_cost (t:DepthPoint) (ε ρ:ℝ):
    t.val^ρ/t.val^ε * ramp t.val (B.σ t) ≤ 2*t.val^(power B.α ε ρ):=by
  have p:=t.property.1
  have m:=t.property.2
  rw [B.ramp_width,←rpow_sub p,mul_add,←rpow_add p,←mul_div_assoc,mul_one,
    ←rpow_sub_one p.ne']
  rw [two_mul]
  exact add_le_add (rpow_le_rpow_of_exponent_ge p m
    (min_le_of_right_le (min_le_left ..))) (rpow_le_rpow_of_exponent_ge p m
      (min_le_of_right_le (min_le_right ..)))

end Chords
end UV.CriticalWilson
