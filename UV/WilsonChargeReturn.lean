import UV.WilsonPhotonFeature

/-! Normalization of the original marked return on positive depths,
including its precise pushforward and common Bessel mass. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
private def positiveDepth (L : ℝ) : VisitDepth :=
  ⟨if 0<L then L else 1,by split_ifs with h; exact h; exact (zero_lt_one : (0:ℝ)<1)⟩

private theorem positive_depth_measurable : Measurable positiveDepth := by
  exact ((measurable_id : Measurable (id : ℝ→ℝ)).ite (measurableSet_Ioi (a:=(0:ℝ))) (measurable_const (a:=(1:ℝ)))).subtype_mk

def returnMass (d : ℝ) := ENNReal.ofReal (modifiedBesselK 0 (2*d)/Real.pi)

theorem return_mass_exact {d : ℝ} (hd : 0<d) :
    wilsonNormalReturnMeasure d univ=returnMass d ∧ 0<returnMass d ∧ returnMass d<⊤ := by
  have h := wilson_return_measure_moment hd 0
  simp only [Real.rpow_zero,ENNReal.ofReal_one,lintegral_one] at h
  have q := wilson_marked_return_moment hd 0
  simp only [Real.rpow_zero,one_mul] at q
  have pos := wilson_marked_return_mass_pos hd
  rw [q] at pos
  unfold returnMass
  rw [show modifiedBesselK 0 (2*d)/Real.pi = 1/Real.pi*modifiedBesselK 0 (2*d) by ring]
  exact ⟨h,ENNReal.ofReal_pos.mpr pos,ENNReal.ofReal_lt_top⟩

def normalizedReturn (d : ℝ) : Measure VisitDepth :=
  (returnMass d)⁻¹ • (wilsonNormalReturnMeasure d).map positiveDepth

theorem normalized_return_probability {d : ℝ} (hd : 0<d) : IsProbabilityMeasure (normalizedReturn d) := by
  obtain ⟨mass,nonzero,finite⟩ := return_mass_exact hd
  constructor
  rw [normalizedReturn,Measure.smul_apply,smul_eq_mul,Measure.map_apply positive_depth_measurable MeasurableSet.univ,
    preimage_univ,mass,ENNReal.inv_mul_cancel nonzero.ne' finite.ne]

theorem normalized_return_projection (d : ℝ) :
    (normalizedReturn d).map Subtype.val=(returnMass d)⁻¹ • wilsonNormalReturnMeasure d := by
  rw [normalizedReturn,Measure.map_smul,Measure.map_map measurable_subtype_coe positive_depth_measurable]
  congr 1
  have hpos : ∀ᵐ L ∂wilsonNormalReturnMeasure d, 0<L := by
    rw [wilsonNormalReturnMeasure,ae_withDensity_iff (by fun_prop)]
    exact (ae_restrict_mem measurableSet_Ioi).mono fun L hL _ => hL
  have eq : (Subtype.val ∘ positiveDepth)=ᵐ[wilsonNormalReturnMeasure d] id :=
    hpos.mono fun L hL => by simp [positiveDepth,hL]
  rw [Measure.map_congr eq,Measure.map_id]

end UV.WilsonCharge
