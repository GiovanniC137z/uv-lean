import UV.ScalarWeakLine

/-! Weak-limit criterion for every profile and every test. Both directions require genuine eventually integrable pairings. The directed limit is rigid even if it is supplied first as an arbitrary element of the carrier. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


variable (d : Plane E) (ε : Evolution) (φ : ℂ → ℂ) (a m : ℝ)

def Plane.LineValue (f : RawProbe) (v : QuotientCarrier) : Prop :=
  (∀ᶠ h in poleBoundaryHeights, Integrable (d.testLine ε φ a m f h)) ∧
  Tendsto (fun h => d.scalarLinePairing ε h φ a m f) poleBoundaryHeights (𝓝 v)

theorem Plane.assemble_line {f : RawProbe} {z : ℂ}
    (hz : WeakValue (d.rawWeight ε φ a m) (runningAxialTest f) z) :
    d.LineValue ε φ a m f (directed (d.linePhase ε * z)) := by
  refine ⟨hz.1.mono fun h hi => (d.testLine_integrable ε φ a m f h).mpr hi,?_⟩
  apply (directed_shell_readout_continuous.continuousAt.tendsto.comp
    (hz.2.const_mul (d.linePhase ε))).congr'
  exact hz.1.mono fun h hi => (d.testLine_integral ε φ a m f h hi).symm

theorem Plane.recover_line {f : RawProbe} {v : QuotientCarrier}
    (hv : d.LineValue ε φ a m f v) :
    WeakValue (d.rawWeight ε φ a m) (runningAxialTest f)
      ((d.linePhase ε)⁻¹ * (quotientCharacterEquiv v).1) := by
  have hi := hv.1.mono fun h hh => (d.testLine_integrable ε φ a m f h).mp hh
  have hread : Continuous (fun x : QuotientCarrier => (quotientCharacterEquiv x).1) :=
    continuous_fst.comp quotientCharacterIsometry.continuous
  refine ⟨hi,((hread.continuousAt.tendsto.comp hv.2).const_mul (d.linePhase ε)⁻¹).congr' ?_⟩
  filter_upwards [hi] with h hhi
  simp only [Function.comp_apply,d.testLine_integral ε φ a m f h hhi,directed,
    AlgEquiv.apply_symm_apply,←mul_assoc,inv_mul_cancel₀ (d.linePhase_ne ε),one_mul]
  rfl

theorem Plane.line_criterion (f : RawProbe) (v : QuotientCarrier) :
    d.LineValue ε φ a m f v ↔
      ∃ z : ℂ, WeakValue (d.rawWeight ε φ a m) (runningAxialTest f) z ∧
        v = directed (d.linePhase ε * z) := by
  letI := pole_boundary_heights_neBot
  constructor
  · intro hv
    have h := d.recover_line ε φ a m hv
    exact ⟨_,h,tendsto_nhds_unique hv.2 (d.assemble_line ε φ a m h).2⟩
  rintro ⟨_,h,rfl⟩
  exact d.assemble_line ε φ a m h

theorem Plane.common_domain_iff (f : RawProbe) :
    f ∈ jointDomain (d.rawWeight ε φ a m) ↔
      (∃ z, WeakValue (d.rawWeight ε φ a m) f z) ∧ ∃ v, d.LineValue ε φ a m f v := by
  constructor
  · rintro ⟨h,_,hz⟩
    exact ⟨h,_,d.assemble_line ε φ a m hz⟩
  rintro ⟨h,_,hv⟩
  exact ⟨h,_,d.recover_line ε φ a m hv⟩

end UV.SectorPlane
