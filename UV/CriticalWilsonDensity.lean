import UV.CriticalWilsonRadial

/-! The actual radial density, its complete mixed open minors, and the absolute variation on the original joint law. -/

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

def totalLaw:=(ν).prod μ
def integrand (J:Sample→ℂ) (n:ℕ) (e:ℝ) (z:DepthPoint × Sample):=
  G.rho z.1 • B.priced v w J n z.1 e z.2
def magnitude (J:Sample→ℂ) (n:ℕ) (t:DepthPoint) (e:ℝ):=
  ∫ X,‖B.integrand v w G J n e (t,X)‖ ∂μ
def radial (J:Sample→ℂ) (t:DepthPoint) (e:ℝ):=G.rho t • B.avg v w J t e
def value (J:Sample→ℂ) (e:ℝ):=∫ t:DepthPoint,B.radial v w G J t e

theorem rho_nn (t:DepthPoint):0≤G.rho t:=sq_nonneg _

theorem magnitude_eq (J:Sample→ℂ) (n:ℕ) (t:DepthPoint) (e:ℝ):
    B.magnitude v w G J n t e=G.rho t*(∫ X,‖B.priced v w J n t e X‖ ∂μ):=by
  simp only [magnitude,integrand,norm_smul,Real.norm_of_nonneg (rho_nn G t),integral_const_mul]

include h
theorem integrand_meas (n:ℕ) (e:ℝ): Measurable (B.integrand v w G J n e):=
  (G.continuous.measurable.comp measurable_fst).smul (B.priced_meas v w h n e)

theorem integrand_int (n:ℕ) (t:DepthPoint) (e:ℝ):
    Integrable (fun X=> B.integrand v w G J n e (t,X)) μ:=
  (B.priced_int v w h n t e).smul (G.rho t)

theorem radial_smooth (t:DepthPoint):ContDiff ℝ ∞ (B.radial v w G J t):=
  (B.avg_orders v w h t).1.const_smul (G.rho t)

theorem radial_order (n:ℕ) (t:DepthPoint) (e:ℝ):
    iteratedDeriv n (B.radial v w G J t) e = ∫ X,B.integrand v w G J n e (t,X) ∂μ:=by
  have a:=B.avg_orders v w h t
  change iteratedDeriv n (G.rho t • B.avg v w J t) e = _
  rw [iteratedDeriv_const_smul ((contDiff_infty.mp a.1 n).contDiffAt) (G.rho t),a.2 n]
  exact (integral_smul («μ»:=μ) (G.rho t) (B.priced v w J n t e)).symm

theorem radial_meas (n:ℕ) (e:ℝ):
    Measurable (fun t=>iteratedDeriv n (B.radial v w G J t) e):=by
  simp_rw [B.radial_order v w G h]
  exact (B.integrand_meas v w G h n e).stronglyMeasurable.integral_prod_right'.measurable

theorem radial_norm (n:ℕ) (t:DepthPoint) (e:ℝ):
    ‖iteratedDeriv n (B.radial v w G J t) e‖ ≤ B.magnitude v w G J n t e:=by
  rw [B.radial_order v w G h]
  exact norm_integral_le_integral_norm _

end Chords
end UV.CriticalWilson
