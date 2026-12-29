import UV.OpticalEndpointFormKernel
import UV.OpticalEndpointArbitraryInvoice
import UV.OpticalEndpointOrderedVolume

/-! The equal-time Wilson kernel is the spatial heat hop evaluated at a fixed radius. Freezing is used only to read a spatial slice in the form. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.OpticalMoment UV.SectorPlane SlabKernel UV.OpticalMoment.AllStrength
namespace Band
variable {I Ω:Type} [MeasurableSpace Ω]
open UV.OpticalMoment.Model
variable {cal:Bool} (M:Model cal)

def fixed (r:ℝ):M.Path:=⟨ContinuousMap.const ℝ (clamp r),fun _ _=>(clamp_mem r).1⟩
theorem fixed_m:Measurable (fixed M):=by
  let K (r:Ioi (0:ℝ)):M.Path:=⟨ContinuousMap.const ℝ r.val,fun _ _=>r.property⟩
  have c:Continuous K:=(ContinuousMap.continuous_const'.comp continuous_subtype_val).subtype_mk _
  exact c.measurable.comp (f:=fun r=>⟨clamp r,(clamp_mem r).1⟩) clamp_m.subtype_mk
theorem fixed_in (r:ℝ):M.inside (fixed M r):=fun _ _=>(clamp_mem r).2

def spatial (e r:ℝ) (A:Flux):Bounded Mesh:=
  (M.movingBackground (fixed M r) A e).toEntry.atTime M.T

theorem spatial_exact (e r:ℝ) (A:Flux) (x y:Mesh):
    (spatial M e r A).val x y=M.spatialStep (fixed M r) A e M.T x y:=by
  change (M.movingBackground (fixed M r) A e).hop M.T x y=_
  rw [Model.movingBackground]
  simp only [if_pos (fixed_in M r)]

theorem spatial_m (e:ℝ) {A:ℝ×Ω→Flux} (m:flux_m A):
    Measurable (fun z:((ℝ×Ω) × Mesh) × Mesh=>(spatial M e z.1.1.1 (A z.1.1)).val z.1.2 z.2):=by
  simp only [spatial_exact]
  exact M.spatialStep_m ((fixed_m M).comp measurable_fst.fst.fst)
    (flux_comp m measurable_fst.fst) measurable_const measurable_const measurable_fst.snd measurable_snd

theorem dominant {r:ℝ} (h:r∈Ioc (0:ℝ) 1):M.E.rate r≤4*r^(-M.E.detPower):=by
  have w {s:ℝ} (b:s≤M.E.detPower):r^(-s)≤r^(-M.E.detPower):=
    rpow_le_rpow_of_exponent_ge h.1 h.2 (neg_le_neg b)
  have u:1≤r^(-M.E.detPower):=by simpa using w M.E.powers.2.2.2.2.2
  have a:=M.E.ha
  have b:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) M.E.b) a.le
  have c:(M.E.b:ℝ)*M.E.α≤M.E.detPower:=by unfold Exponents.detPower;linarith
  have d:M.E.γ≤M.E.detPower:=by
    unfold Exponents.detPower
    cases cal
    · have t:M.E.α=1:=M.E.sub
      have g:M.E.γ=1:=M.E.close
      linarith
    · have g:M.E.γ≤M.E.α/2:=M.E.close
      linarith
  rw [M.E.rate_formula h.1]
  linarith only [u,w c,w d]

end Band

end UV.WilsonForm
