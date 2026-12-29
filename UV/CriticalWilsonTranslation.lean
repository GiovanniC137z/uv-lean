import UV.CriticalWilsonScore

/-! Exact joint Cameron–Martin translation of the boundary field ahead of harmonic extension. This identity includes the counter-shift of an undamped source, its complex amplitudes, and absolute integrability of the original integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical
open UV.HeatLinkProbe
local notation "μ" => commonGaussian 4
local notation "Slot" => ModeSlot 4
open Tame
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
namespace Family
variable (F:Family I)
open Chords
attribute [local instance] Measure.Subtype.measureSpace
local notation "Z" => (DepthPoint × Sample)
local notation "ν" => (volume:Measure DepthPoint)

def displaced (T:Z→ℂ) (x:E) (z:Z):=T (z.1,z.2+F.move x)*F.external x z.2

theorem shift_joint {T:(DepthPoint × Sample)→ℂ} (h:Tested T) (x:E):
    Integrable (F.displaced T x) totalLaw ∧
    (∫ z,F.displaced T x z ∂totalLaw)=evaluate T F.change x:=by
  let g (X:Sample):=X+F.move x
  let p:=Prod.map (id:DepthPoint→DepthPoint) g
  let w:=shiftDensity (F.move x) (linear (F.move x))
  let R (z:Z):=ENNReal.ofReal (w z.2)
  have g₁:Measurable g:=measurable_id'.add_const _
  have p₁:Measurable p:=measurable_id.prodMap g₁
  have r:Measurable R:=(F.shift_meas x).ennreal_ofReal.comp measurable_snd
  have b:∀ᵐ z ∂totalLaw,R z<⊤:=.of_forall fun _=>ENNReal.ofReal_lt_top
  have m:totalLaw.map p=totalLaw.withDensity R:=by
    change ((ν).prod μ).map (Prod.map id _) = _
    rw [←Measure.map_prod_map _ _ measurable_id g₁,Measure.map_id,(F.move_ok x).translate,
      prod_withDensity_right]
    · rfl
    exact (F.shift_meas x).ennreal_ofReal
  let W (z:Z):=T z * F.external x (z.2 - F.move x)
  have u:Measurable W:=h.meas.mul ((F.external_meas x).comp (measurable_snd.sub_const _))
  have d:(fun z:Z=>(R z).toReal • W z)=ᵐ[totalLaw] (fun z:Z=>T z*F.change x z.2):=by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae regular_ae] with z hz
    change (ENNReal.ofReal (w z.2)).toReal • (T z*F.external x _) = _
    rw [ENNReal.toReal_ofReal (show 0≤w z.2 from (exp_pos _).le),Complex.real_smul,
      F.translated x hz,change]
    exact mul_left_comm _ _ _
  have a:F.displaced T x=W ∘ p:=by
    funext z
    change T (z.1,z.2+F.move x)*F.external x z.2=
      T (z.1,z.2+F.move x)*F.external x (z.2+F.move x-F.move x)
    rw [add_sub_cancel_right]
  rw [a,←integrable_map_measure u.aestronglyMeasurable p₁.aemeasurable]
  change _ ∧ (∫ z:Z,W (p z) ∂totalLaw)=_
  rw [←integral_map p₁.aemeasurable u.aestronglyMeasurable,m,
    integrable_withDensity_iff_integrable_smul₀' r.aemeasurable b,
    integral_withDensity_eq_integral_toReal_smul r b]
  exact ⟨(h.test (F.lawful.insert x)).congr d.symm,integral_congr_ae d⟩

end Family
end UV.CriticalWilson
