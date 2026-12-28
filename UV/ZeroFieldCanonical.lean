import UV.ZeroCollarMultiplicity
import UV.MagneticNormalSpectrum

/-! Relate the canonical complex mode space to the real radial Green
eigenbases, preserving the neutral channel and every signed integer. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open UV.ExpandedPositiveHeatGreen UV.ExpandedNormalWord UV.CollarEigenmode
open UV.ExpandedNeutralRadial
open scoped Topology InnerProductSpace
open private heatWeight from UV.MagneticNormalSpectrum
namespace UV.HorizontalField

set_option maxHeartbeats 1500000

variable {t : ℝ}

theorem basis_trace {d : ℝ} (ht : 0<t)
    {G : RealRadialL2 →L[ℝ] RealRadialL2} (h : shiftedGreen d=G)
    (B : RadialGreenBasis G) :
    HasSum (fun i => exp (-t*(B.eigenvalue i)⁻¹)) (heat radialFamily t (d^2)) := by
  subst G
  exact (channel_trace radialFamily B ht).congr_fun (fun i => (heat_entry B ht.le i).symm)

theorem spectrum_row (ht : 0<t) (S : NormalWordSpectra) (j : ℤ) :
    HasSum (fun i => exp (-t*((S.data j).eigenvalue i)⁻¹))
      (sample (heat radialFamily t) 0 j) := by
  change HasSum (fun i => exp (-t*((S.modePackage j).2.eigenvalue i)⁻¹))
    (heat radialFamily t (((j:ℝ)-0)^2))
  rw [sub_zero]
  by_cases hj : j=0
  · rw [S.modePackage_zero j hj]
    exact basis_trace ht (d:=j) (dif_pos (by exact_mod_cast hj)) S.neutral
  rw [S.modePackage_nonzero j hj]
  exact basis_trace ht (d:=j) (dif_neg (by exact_mod_cast hj)) (S.charged ⟨j,hj⟩)

theorem canonical_trace (ht : 0<t) :
    HasSum (fun i : ModeIndex => exp (-t*modeRate i)) (periodicTrace shiftBasis t 0) := by
  have hr := spectrum_row ht canonicalNormalWordSpectra
  have h := heat_summable radialFamily ht 0
  have hs : Summable (fun i : ModeIndex => exp (-t*modeRate i)) :=
    (summable_sigma_of_nonneg (fun _ => exp_nonneg _)).mpr
      ⟨fun j => (hr j).summable,h.congr fun j => (hr j).tsum_eq.symm⟩
  rw [periodic_eq shiftBasis ht]
  unfold angular
  rw [←(hs.hasSum.sigma hr).unique h.hasSum]
  exact hs.hasSum

theorem heat_on_mode (ht : 0<t) (i : ModeIndex) :
    normalModeHeat t (modes i)=(exp (-t*modeRate i):ℂ) • modes i := by
  unfold normalModeHeat
  rw [UV.ExpandedRadialOperator.spectralMultiplier_on_basis]
  simp [heatWeight,max_eq_left ht.le,neg_mul]

theorem product_entry (ht : 0<t) (κ b : ℝ) (i : ModeIndex) :
    (⟪modes i,productLoss t κ b (modes i)⟫_ℂ).re =
      scalarMagneticLoss b (κ*t)*exp (-t*modeRate i) := by
  rw [productLoss,ContinuousLinearMap.smul_apply,heat_on_mode ht,
    ←Complex.coe_smul,inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    modes.orthonormal.norm_eq_one]
  generalize exp (-t*modeRate i) = a
  simp

theorem product_trace (ht : 0<t) (κ b : ℝ) :
    HasSum (fun i => (⟪modes i,productLoss t κ b (modes i)⟫_ℂ).re)
      (scalarMagneticLoss b (κ*t)*periodicTrace shiftBasis t 0) := by
  simp_rw [product_entry ht]
  exact (canonical_trace ht).mul_left _

end UV.HorizontalField
