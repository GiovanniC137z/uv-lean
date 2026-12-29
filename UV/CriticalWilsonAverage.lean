import UV.CriticalWilsonInsert

/-! Differentiation through the full Gaussian integral at each strictly positive depth. Measurability holds jointly in depth and sample, independently of the estimated grid. -/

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
local notation "μ" => commonGaussian 4
variable {J:Sample→ℂ} (h:Insert J)

def avg (J:Sample→ℂ) (t:DepthPoint) (e:ℝ) :=
  ∫ X,B.rawSource v w t X e*J X ∂μ

def priced (J:Sample→ℂ) (n:ℕ) (t:DepthPoint) (e:ℝ) (X:Sample) :=
  iteratedDeriv n (B.rawSource v w t X) e*J X

theorem raw_smooth (t:DepthPoint) (X:Sample):ContDiff ℝ ∞ (B.rawSource v w t X):=by
  obtain ⟨_,_,s⟩:=(B.readouts zero_lt_one).choose_spec t
  exact (B.fixed_jets v w s).smooth X

include h
theorem priced_meas (n:ℕ) (e:ℝ):
    Measurable (fun z:DepthPoint × Sample=>B.priced v w J n z.1 e z.2):=
  (measurable_jet (f:=fun z:DepthPoint × Sample=>B.rawSource v w z.1 z.2)
    (fun z=>B.raw_smooth v w z.1 z.2) (B.raw_meas v w) n e).mul (h.meas.comp measurable_snd)

theorem avg_meas (e:ℝ):Measurable (fun t=>B.avg v w J t e):=
  ((B.raw_meas v w e).mul (h.meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem avg_orders (t:DepthPoint):
    ContDiff ℝ ∞ (B.avg v w J t) ∧
      ∀ n,iteratedDeriv n (B.avg v w J t)=fun e=>∫ X,B.priced v w J n t e X ∂μ:=by
  obtain ⟨_,d,s⟩:=(B.readouts zero_lt_one).choose_spec t
  exact mean_jets (B.fixed_jets v w s) (P:=μ) (J:=J)
    (fun e=>(((B.raw_meas v w e).comp
      (measurable_const.prodMk measurable_id')).mul h.meas).aestronglyMeasurable)
    (fun k=>(d.weight h k).1)

theorem priced_int (n:ℕ) (t:DepthPoint) (e:ℝ):Integrable (B.priced v w J n t e) μ:=by
  obtain ⟨_,d,s⟩:=(B.readouts zero_lt_one).choose_spec t
  obtain ⟨f,hf,b⟩:=weighted_majorant (B.fixed_jets v w s) (J:=J)
    (P:=μ) (fun k=>(d.weight h k).1) n
  exact hf.mono' ((B.priced_meas v w h n e).comp
    (measurable_const.prodMk measurable_id')).aestronglyMeasurable (.of_forall (fun X=>b X e))

theorem avg_norm (n:ℕ) (t:DepthPoint) (e:ℝ):
    ‖iteratedDeriv n (B.avg v w J t) e‖≤∫ X,‖B.priced v w J n t e X‖ ∂μ:=by
  rw [(B.avg_orders v w h t).2]
  exact norm_integral_le_integral_norm _

end Chords
end UV.CriticalWilson
