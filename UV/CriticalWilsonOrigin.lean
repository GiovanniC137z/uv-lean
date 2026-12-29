import UV.CriticalWilsonSplitMean

/-! Every charge variation at the origin is absolutely integrable. The equality with an ordinary derivative of the integrated source is asserted separately. -/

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
variable (G:Ground)
local notation "μ" => commonGaussian 4
local notation "ν" => (volume:Measure DepthPoint)
variable {J:Sample→ℂ} (h:Insert J)
open scoped Asymptotics
variable (a:B.Admitted G)

def jet (J:Sample→ℂ) (k:ℕ):=(k.factorial:ℝ)⁻¹ • B.native v w G J k 0

include h a
theorem origin_absolute (n:ℕ):B.Absolute v w G J n 0:=by
  apply B.absolute v w G h (B.window_orders v w G a zero_le_one zero_le_two
    (by linarith [B.hα]) n 0) (by norm_num)
  intro t
  exact show |(0:ℝ)|≤1*t.val^(2:ℝ) from by
    rw [abs_zero,one_mul]; exact rpow_nonneg t.property.1.le _

theorem split_order {n:ℕ} {ρ z:ℝ} (p:0<ρ) (q:0<7*B.α-6+4*ρ)
    (f:B.Major v w G n z (fun _=>univ)) (d:-1<z) (N:ℕ):
    Quantified (B.derivative v w G J n) (fun k=>(k.factorial:ℝ)⁻¹ •
      B.native v w G J (k+n) 0) N ((z+1)/ρ):=by
  let F (t:DepthPoint):=iteratedDeriv n (B.radial v w G J t)
  have s (t:DepthPoint):ContDiff ℝ ∞ (F t):=derived_smooth (B.radial_smooth v w G h t) _
  have i (e:ℝ):Integrable (fun t=>F t e) ν:=
    (B.absolute v w G h f d (fun _=>mem_univ _)).2.1
  have j (k:ℕ):Integrable (fun t=>iteratedDeriv k (F t) 0) ν:=by
    simp only [F,reindex]
    exact (B.origin_absolute v w G h a (k+n)).2.1
  have g:coeff F=(fun k=>(k.factorial:ℝ)⁻¹ • B.native v w G J (k+n) 0):=by
    funext k
    simp only [coeff,F,reindex,←(B.origin_absolute v w G h a (k+n)).2.2,derivative]
  obtain ⟨C,c,u⟩:=f (amount J)
  rw [←g]
  apply split_mean N F p d s i j c
  · exact fun t e=>(B.radial_norm v w G h n t e).trans (u h le_rfl t e (mem_univ _))
  intro k
  obtain ⟨K,b,m⟩:=B.window_orders v w G a zero_le_one p.le q (k+n) z (amount J)
  refine ⟨K,b,fun t x hx=>?_⟩
  unfold F
  rw [reindex]
  exact (B.radial_norm v w G h _ t x).trans (m h le_rfl t x
    (show |x|≤1*t.val^ρ by rwa [one_mul]))

theorem origin_quantitative {ρ:ℝ} (p:0<ρ) (q:0<7*B.α-6+4*ρ) (N:ℕ):
    Quantified (B.value v w G J) (B.jet v w G J) N ((G.d+1)/ρ):=by
  have m:=B.split_order v w G h a p q (B.zeroth v w G a) (by linarith [G.hd]) N
  rw [derivative_zero] at m
  exact m

end Chords
end UV.CriticalWilson
