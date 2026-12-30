import UV.ScalarWeakLimit

/-! Actual carrier integrands. Preserve the unit over the axial momentum, the reflected character and the identical vectorial displacement in numerator and denominator. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


variable (d : Plane E) (ε : Evolution) (φ : ℂ → ℂ) (a m : ℝ)

def Plane.rawWeight (h : Height) (q : MassiveMomentum) :=
  d.scalarKernelReadout ε a φ h (shellSquare q.1 q.2) * d.poleCoefficient ε h (massiveD m q)

def Plane.testLine (f : RawProbe) (h : Height) (q : MassiveMomentum) :=
  directed (f q) * (if hq : q.1 ≠ 0 then d.scalarLine ε h φ a m q.1 q.2 hq else 0)

def Plane.linePhase := Complex.I * (d.eta ε : ℂ)

theorem Plane.linePhase_ne : d.linePhase ε ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (fun hz => by
    have := d.eta_sq ε; rw [hz] at this; norm_num at this))

theorem Plane.testLine_value (f : RawProbe) (h : Height) :
    d.testLine ε φ a m f h =ᵐ[volume]
      fun q => directed (d.linePhase ε * (runningAxialTest f q * d.rawWeight ε φ a m h q)) := by
  filter_upwards [real_axial_nonzero_ae] with q hq
  simp only [testLine,dif_pos hq,scalarLine,d.pole_inverse_complex,←directed_mul,linePhase,
    rawWeight,d.pole_coefficient_eq_inv,scalarKernelReadout,shiftedShellCoefficient,
    massiveD,runningAxialTest,Complex.ofReal_mul]
  congr 1
  ring

theorem directed_integrable_iff {g : RawProbe} :
    Integrable (fun q => directed (g q)) ↔ Integrable g := by
  constructor
  · intro hi
    have hm := (quotientCharacterIsometry.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi).fst
    exact hm.congr <| Eventually.of_forall fun x => by
      change (quotientCharacterEquiv (directed (g x))).1 = _
      rw [directed,AlgEquiv.apply_symm_apply]
  intro hi
  exact hi.norm.mono'
    (directed_shell_readout_continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp [quotient_character_norm,directed])

theorem Plane.testLine_integrable (f : RawProbe) (h : Height) :
    Integrable (d.testLine ε φ a m f h) ↔
      Integrable (fun q => runningAxialTest f q * d.rawWeight ε φ a m h q) := by
  rw [integrable_congr (d.testLine_value ε φ a m f h),directed_integrable_iff]
  refine ⟨fun hi => ?_, fun hi => hi.const_mul _⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ (d.linePhase_ne ε),one_mul] using
    hi.const_mul (d.linePhase ε)⁻¹

theorem Plane.testLine_integral (f : RawProbe) (h : Height)
    (hi : Integrable (fun q => runningAxialTest f q * d.rawWeight ε φ a m h q)) :
    d.scalarLinePairing ε h φ a m f =
      directed (d.linePhase ε * d.extractedResolventPair ε h φ a m (runningAxialTest f)) := by
  change (∫ q, d.testLine ε φ a m f h q) = _
  rw [integral_congr_ae (d.testLine_value ε φ a m f h),
    directed_integral (hi.const_mul _),integral_const_mul]
  rfl

end UV.SectorPlane
