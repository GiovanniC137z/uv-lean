import UV.CriticalWilsonModel

/-! Sharp moment control of the sampled Wilson point at all depths. Dependence of the bound on the sample changes neither the source nor its derivatives. -/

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

def bill (t:DepthPoint) := exp ((mainScale B.D B.m/2)*t.val^(-(3*B.α)))
theorem bill_pos (t:DepthPoint):0<B.bill t:=exp_pos _

def toll (α ε:ℝ):=1+α+ε

structure Readout (ε:ℝ) (t:DepthPoint) (X:Sample) (u:ℝ) where
  one:1≤u
  p:Point B.D
  width:p.σ=B.σ t
  same:p.F.A=B.A t X
  scale:p.scale=4*u*t.val^(-toll B.α ε)
  gradient:Gradient (B.σ t) (B.A t X) (40*(u/t.val^ε)*ramp t.val (B.σ t))

variable {B:Chords} {ε u:ℝ} {t:DepthPoint} {X:Sample}

theorem Readout.bare (a:B.Readout ε t X u):a.p.bare B.m=B.bill t:=by
  have hr:=t.property.1
  rw [Point.bare,Point.lead,bill,a.width,show (B.σ t)^6=((B.σ t)^2)^3 by ring,
    B.square,←rpow_mul_natCast hr.le,rpow_neg hr.le]
  push_cast
  congr 1
  ring_nf

theorem Readout.source (a:B.Readout ε t X u)
    (v w:Fin l→SpinSpace B.D.basis):
    Point.source B.hm v w a.p=B.rawSource v w t X:=by
  obtain ⟨o,⟨σ,hs,hσ,⟨A,c,M,n,h⟩,g,d,M',n',h'⟩,s,e,_,_⟩:=a
  change σ=B.σ t at s
  change A=B.A t X at e
  subst σ A
  rfl

theorem toll_scale {r:ℝ} (hr:0<r) (α:ℝ):
    4*(u/r^ε)/r/r^α=4*u*r^(-toll α ε):=by
  rw [toll,rpow_neg hr.le,rpow_add hr,rpow_add hr,rpow_one]
  ring

theorem readouts (B:Chords) (hε:0<ε):
    ∃ T:ℕ→ℝ, ∀ t:DepthPoint,∃ U:Sample→ℝ, Budget T U ∧
      ∀ X,Nonempty (B.Readout ε t X (U X)):=by
  obtain ⟨C,hC,g⟩:=exists_ball B.D
  let L:=24+⌈B.α/2⌉₊
  refine ⟨meshBudget B.D C B.s ε L,fun t=>?_⟩
  have d:=t.property.1
  have m:t.val^L≤B.σ t:=by
    rw [B.width_eq,←rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge d t.property.2 ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_add_left ..)))
  obtain ⟨U,a,hOne,h⟩:=sampled_net B.D B.s hε hC (Nat.le_add_right ..) t (B.pos t) (B.small t) m
  refine ⟨U,a,fun X=>?_⟩
  have p:=h X
  have u₀:=hOne X
  have o':1≤4*(U X/t.val^ε)/t.val:=(le_div_iff₀ d).mpr (by
    rw [one_mul]; linarith only [p.one,t.property.2])
  let P:Point B.D := ⟨B.σ t,B.pos t,B.small t,baseField B.D d B.s X,B.smooth t X,
    B.per t X,_,o',all_points p g (B.per t X)⟩
  refine ⟨⟨u₀,P,rfl,rfl,?_,sampled_gradient p g (B.per t X)⟩⟩
  change 4*(U X/t.val^ε)/t.val/(B.σ t)^2=_
  rw [B.square,toll_scale d]

end Chords
end UV.CriticalWilson
