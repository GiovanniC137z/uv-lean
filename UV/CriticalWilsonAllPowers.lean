import UV.CriticalWilsonPrices

/-! Arbitrary powers in the shrinking charge interval at every finite variation order. The exponent is chosen independently of the sample. -/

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

theorem window_price (k:0≤K) (g:0<gain B.α ε ρ) (n:ℕ) (z:ℝ):
    B.Price v w n ε z (window K ρ):=by
  let j:=Point.reach n
  let h:=costPower B.α ε j
  obtain ⟨N,d⟩:=exists_nat_gt ((z-h)/gain B.α ε ρ)
  have c:z≤gain B.α ε ρ*N+h:=by linarith only [(div_lt_iff₀' g).mp d]
  obtain ⟨C,hC,l⟩:=open_window B.hm v w n N
  let A:=C*(spendCost K)^N*4^j
  have a:0≤A:=by have:=spend_pos K;unfold A;positivity
  refine ⟨A,a,4*N+j,fun t X U r e he=>?_⟩
  obtain ⟨S,Q,g',h₁,h₂,b⟩:=B.enclosed r k he
  rw [←r.source v w]
  apply (l r.p e S Q g' h₁ h₂).trans
  rw [r.bare,B.scale_pow r]
  have p:=t.property.1
  have l₀:=bill_pos B t
  have u:=zero_lt_one.trans_le r.one
  have y:0≤spend r.p.σ S:=by have:=r.p.hs;unfold spend;positivity
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y b N) (by positivity)) (by positivity)).trans
  calc
    _ = A*B.bill t*t.val^(gain B.α ε ρ*N+h)*U^(4*N+j):=by
      rw [rpow_add p,rpow_mul_natCast p.le,pow_add,pow_mul]
      unfold A h j
      ring
    _ ≤ _ :=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge p t.property.2 c) (by positivity)) (by positivity)

theorem fixed_jets {t:DepthPoint} {V₀:Sample→ℝ}
    (a:∀ X,Nonempty (B.Readout ε t X (V₀ X))):
    Jets V₀ (B.rawSource v w t):=by
  constructor
  · intro X
    obtain ⟨r⟩:=a X
    rw [←r.source v w]
    exact Point.source_smooth B.hm v w _
  intro n
  obtain ⟨C,hC,k,f⟩:=B.global_price v w ε n
  have p:=t.property.1
  have l₀:=bill_pos B t
  exact ⟨_,mul_nonneg (mul_nonneg hC l₀.le) (rpow_nonneg p.le _),k,
    fun X e=>f t X _ (a X).some e (mem_univ _)⟩

end Chords
end UV.CriticalWilson
