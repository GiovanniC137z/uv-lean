import UV.ZeroBoxUniformChart

/-! A Borel extension of the normalized transverse projection. Two choices on the singular line may differ on an actual lattice. They agree locally at almost every continuum momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

structure Selection (b : Pol) where
  get : Spatial → Pol
  measurable : Measurable get
  normal : ∀ p,⟪p,(get p).val⟫ = 0
  agree : ∀ p, p ≠ 0 → project p b ≠ 0 → get p = steer b p

def standard (b : Pol) : Selection b :=
  ⟨steer b,steer_measurable b,perpendicular b, fun _ _ _ => rfl⟩

namespace Selection
variable {b : Pol} (P : Selection b)

theorem local_agreement {p : Spatial} (h : shadow b p ≠ 0) :
    P.get =ᶠ[𝓝 p] steer b := by
  filter_upwards [((shadow b).continuous_of_finiteDimensional.tendsto p).eventually
    (eventually_ne_nhds h)] with v hv
  refine P.agree v (fun e => hv (by rw [e,map_zero])) (fun e => hv ?_)
  change ⟪v,(unit_perp b.val).choose.val⟫ • (unit_perp b.val).choose.val = (0 : Spatial)
  rw [parallel_perp b e,zero_smul]

theorem unit (p : Spatial) : ‖(P.get p).val‖ = 1 := (P.get p).property

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [(volume : Measure X).IsAddHaarMeasure]

theorem regular {A : X →ₗ[ℝ] Spatial} (ha : Function.Surjective A) :
    ∀ᵐ x : X, ContinuousAt (fun z => P.get (A z)) x ∧ P.get (A x) = steer b (A x) := by
  filter_upwards [chart_ae b ha,affine_null ((shadow b).comp A) 0
    (.inl (shadow_nonzero b ha))] with x hx h
  have he := P.local_agreement (p:=A x) h
  refine ⟨hx.2.congr ?_,he.eq_of_nhds⟩
  exact (A.continuous_of_finiteDimensional.tendsto x).eventually he.symm

end Selection

end UV.BoxLimit.Uniform
