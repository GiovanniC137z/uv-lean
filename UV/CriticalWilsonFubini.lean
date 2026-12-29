import UV.CriticalWilsonRadialPower

/-! Absolute integrability of the original joint law. The imposed majorants are derived for the Maxwell averages of absolute values. -/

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

theorem radial_integrable {z:ℝ} (hz:-1<z) :
    Integrable (fun t:DepthPoint=>t.val^z) ν:=by
  apply (integrableOn_iff_comap_subtypeVal (f:=fun t:ℝ=>t^z) measurableSet_Ioc).mp
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hz

def native (J:Sample→ℂ) (n:ℕ) (e:ℝ):=
  ∫ z,B.integrand v w G J n e z ∂totalLaw
def derivative (J:Sample→ℂ) (n:ℕ) (e:ℝ):=
  ∫ t:DepthPoint,iteratedDeriv n (B.radial v w G J t) e

def Absolute (J:Sample→ℂ) (n:ℕ) (e:ℝ):Prop:=
  Integrable (B.integrand v w G J n e) totalLaw ∧
  Integrable (fun t=>iteratedDeriv n (B.radial v w G J t) e) ν ∧
  B.derivative v w G J n e = B.native v w G J n e

theorem derivative_zero (J:Sample→ℂ):B.derivative v w G J 0=B.value v w G J:=by
  funext e
  simp only [derivative,value,iteratedDeriv_zero]

include h

theorem absolute {n:ℕ} {z e:ℝ} {E:DepthPoint→Set ℝ} (q:B.Major v w G n z E) (hz:-1<z)
    (he:∀ t,e∈E t):B.Absolute v w G J n e:=by
  obtain ⟨C,c,b⟩:=q (amount J)
  have m:=B.integrand_meas v w G h n e
  have a:Integrable (B.integrand v w G J n e) totalLaw:=by
    apply (integrable_prod_iff m.aestronglyMeasurable).mpr
    refine ⟨.of_forall (fun t=>B.integrand_int v w G h n t e),
      ((radial_integrable hz).const_mul C).mono'
        m.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
    exact b h le_rfl t e (he t)
  refine ⟨a,?_,?_⟩
  · simp_rw [B.radial_order v w G h]
    exact a.integral_prod_left
  simp only [derivative,native,B.radial_order v w G h]
  exact (integral_prod (B.integrand v w G J n e) a).symm

end Chords
end UV.CriticalWilson
