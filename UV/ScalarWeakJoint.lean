import UV.ScalarWeakCriterion
import UV.ScalarWeakExtension

/-! Distribution criterion on each compact Cartesian test space. The same coefficient acts on unsigned and sign-multiplied probes. Only the latter multiplies the directed unit. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


variable (d : Plane E) (ε : Evolution) (φ : ℂ → ℂ) (a m : ℝ)

variable (K : TopologicalSpace.Compacts MassiveMomentum)
def Plane.JointBoundary : Prop :=
  ∃ R S : CompactMomentumTest K →L[ℂ] ℂ, ∀ f : CompactMomentumTest K,
    WeakValue (d.rawWeight ε φ a m) f.value (R f) ∧
    WeakValue (d.rawWeight ε φ a m) (runningAxialTest f.value) (S f) ∧
    d.LineValue ε φ a m f.value (directed (d.linePhase ε * S f))

theorem Plane.joint_distribution_iff
    (hi : ∀ h, IntegrableOn (d.rawWeight ε φ a m h) (K : Set MassiveMomentum)) :
    d.JointBoundary ε φ a m K ↔
     ∀ f : CompactMomentumTest K, f.value ∈ jointDomain (d.rawWeight ε φ a m) := by
  let W := d.rawWeight ε φ a m
  let V := fun (h : Height) (q : MassiveMomentum) => (axialSign q.1 : ℂ) * W h q
  have hv (h) : IntegrableOn (V h) (K : Set MassiveMomentum) :=
    integrable_runningAxialSign_mul measurable_fst (hi h)
  constructor
  · rintro ⟨R,S,g⟩ f
    exact ⟨⟨_,(g f).1⟩,_,(g f).2.1⟩
  intro H
  have E (f : RawProbe) (h) : (∫ q, f q * V h q) = ∫ q, runningAxialTest f q * W h q :=
    integral_congr_ae (Eventually.of_forall fun q => by dsimp only [V,runningAxialTest]; ring)
  obtain ⟨R,hR⟩ := compact_momentum_boundary_functional K W hi (fun f => by
    obtain ⟨z,hz⟩ := (H f).1
    exact ⟨z,hz.2⟩)
  obtain ⟨S,hS⟩ := compact_momentum_boundary_functional K V hv (fun f => by
    obtain ⟨z,hz⟩ := (H f).2
    exact ⟨z,hz.2.congr fun h => (E f.value h).symm⟩)
  refine ⟨R,S,fun f => ?_⟩
  obtain ⟨⟨_,hz⟩,_,hw⟩ := H f
  have hh : WeakValue W (runningAxialTest f.value) (S f) :=
    ⟨hw.1,(hS f).congr (E f.value)⟩
  exact ⟨⟨hz.1,hR f⟩,hh,d.assemble_line ε φ a m hh⟩

theorem Plane.scalar_coefficient_signed (f : jointDomain (d.rawWeight ε φ a m))
    (v : QuotientCarrier) :
    d.LineValue ε φ a m f v ↔
      v=directed (d.linePhase ε * unsignedOn _ (signOn _ f)) := by
  letI := pole_boundary_heights_neBot
  have h := d.assemble_line ε φ a m (unsignedOn_value _ (signOn _ f))
  exact ⟨fun hv => tendsto_nhds_unique hv.2 h.2,by rintro rfl; exact h⟩

theorem Plane.signed_unsigned_agree {f g : RawProbe} {z : ℂ} {v : QuotientCarrier}
    (hf : d.LineValue ε φ a m f v)
    (hg : WeakValue (d.rawWeight ε φ a m) g z)
    (he : g =ᵐ[volume] runningAxialTest f) : v=directed (d.linePhase ε * z) := by
  letI := pole_boundary_heights_neBot
  exact tendsto_nhds_unique hf.2 (d.assemble_line ε φ a m (hg.congr he)).2

end UV.SectorPlane
