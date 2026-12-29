import UV.CriticalWilsonRadius

/-! Depth-uniform derivative bounds before integrating the original Maxwell sample. The estimate at orders zero through two has exactly one scale factor per derivative. -/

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

def Price (n:ℕ) (ε z:ℝ) (E:DepthPoint→Set ℝ):Prop:=
  ∃ C:ℝ,0≤C ∧ ∃ k:ℕ,∀ t X U, B.Readout ε t X U → ∀ e∈E t,
    ‖iteratedDeriv n (B.rawSource v w t X) e‖ ≤ C*B.bill t*t.val^z*U^k

def costPower (α ε:ℝ) (n:ℕ):= -toll α ε*(n:ℝ)
def window (K ρ:ℝ) (t:DepthPoint):Set ℝ:={e| |e|≤K*t.val^ρ}

theorem scale_pow (a:B.Readout ε t X U) (n:ℕ):
    a.p.scale^n=4^n*U^n*t.val^costPower B.α ε n:=by
  rw [a.scale,mul_pow,mul_pow,costPower,rpow_mul_natCast t.property.1.le]

theorem low_price (ε:ℝ) (n:ℕ) (hn:n≤2):
    B.Price v w n ε (costPower B.α ε n) (fun _=>univ):=by
  obtain ⟨C,l,h⟩:=Point.source_twice B.hm v w n hn
  refine ⟨C*4^n,by positivity,n,fun t X U a e _=>?_⟩
  rw [←a.source v w]
  apply (h a.p e).trans_eq
  rw [a.bare,B.scale_pow a]
  ring

theorem global_price (ε:ℝ) (n:ℕ):
    B.Price v w n ε (costPower B.α ε (Point.reach n)) (fun _=>univ):=by
  obtain ⟨C,l,h⟩:=Point.source_high B.hm v w n
  refine ⟨C*4^(Point.reach n),by positivity,Point.reach n,fun t X U a e _=>?_⟩
  rw [←a.source v w]
  apply (h a.p e 0 (a.p.no_gain e)).trans_eq
  rw [a.bare,B.scale_pow a,neg_zero,exp_zero]
  ring

theorem enclosed (a:B.Readout ε t X U) (k:0≤K) {e:ℝ} (he:e∈window K ρ t):
    ∃ S Q:ℝ,Gradient a.p.σ a.p.F.A Q ∧ a.p.σ⁻¹≤S ∧ |e| * Q≤S ∧
      spend a.p.σ S ≤ spendCost K*U^4*t.val^gain B.α ε ρ:=by
  rw [a.width,a.same]
  exact ⟨radiusAt K U t.val B.α ε ρ,_,a.gradient,B.width_radius t k a.one,
    B.charge_radius t k a.one he,B.charge_spending t a.one K ε ρ⟩

end Chords
end UV.CriticalWilson
