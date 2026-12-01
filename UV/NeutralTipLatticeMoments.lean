import UV.NeutralTipLatticeScaling
import UV.NeutralTipGroundCharge

/-! The first failed electric moment of the lifted Maxwell hop uses the
actual quartic ground-state preparation and the isotropic spatial heat law. -/
noncomputable section
namespace UV.NeutralTipMaxwell
open UV.SectorPlane UV.NeutralTipCharge MeasureTheory Real Set Filter
open scoped Topology ENNReal

private theorem radial_moment_factor (n : ℕ) {r : ℝ} (hr : 0<r) :
    r^4*((sqrt r)⁻¹)^n=r^(4-(n:ℝ)/2) := by
  rw [sqrt_eq_rpow,←rpow_neg hr.le,←rpow_natCast (r^(-(1/2:ℝ))) n,←rpow_mul hr.le]
  rw [show r^4=r^(4:ℝ) by norm_num,←rpow_add hr]
  congr 1
  ring

/-- On every full-rank spatial torus the neutral Wilson hop has its first
infinite moment at order ten in squared electric charge. The Euclidean
heat displacement and the regular quartic ground mode are both fixed. -/
theorem lattice_neutral_wilson_moments (A : ReciprocalCoordinates) {V κ : ℝ} (hV : 0<V) (hk : 0<κ) :
    let μ := (quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ)
    let W := Function.uncurry (latticeHeatChord A V)
    (∀ n : ℕ, n≤9 → Integrable (fun p => W p^n) μ) ∧
    ¬ Integrable (fun p => W p^10) μ := by
  intro μ W
  obtain ⟨prob,mρ,nn,⟨C,hC,cap⟩,tip⟩ := neutral_density_data
  letI := prob
  letI := heat_step_probability hk
  obtain ⟨⟨B,hB,upper⟩,⟨b,hb,lower⟩⟩ := lattice_chord_scaling A hV
  have hW := lattice_heat_chord_measurable A V
  let H := heatStepLaw κ
  let R := (volume : Measure ℝ).restrict (Ioi 0)
  let ρ := neutralChargeDensity
  have dens : Measurable (fun r : ℝ => ENNReal.ofReal (r^4*ρ r)) := by dsimp only [ρ]; fun_prop
  have phi (n : ℕ) :
      Integrable (fun p => W p^n) μ ↔
      Integrable (fun p : ℝ×Spatial => p.1^4*ρ p.1*W p^n) (R.prod H) := by
    change Integrable (fun p => W p^n) ((R.withDensity _).prod H) ↔ _
    rw [prod_withDensity_left dens]
    have md : Measurable (fun p : ℝ×Spatial => ENNReal.ofReal (p.1^4*ρ p.1)) := dens.comp measurable_fst
    rw [integrable_withDensity_iff_integrable_smul' md (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have nnρ (r : ℝ) : 0≤r^4*ρ r := mul_nonneg (by positivity) (nn r)
    simp_rw [ENNReal.toReal_ofReal (nnρ _)]
    simp only [smul_eq_mul]
  have meas (n : ℕ) : Measurable (fun p : ℝ×Spatial => p.1^4*ρ p.1*W p^n) :=
    (((measurable_fst.pow_const 4).mul (mρ.comp measurable_fst))).mul (hW.pow_const n)
  constructor
  · intro n hn
    rcases eq_or_ne n 0 with rfl | ne
    · simp
    apply (phi n).2
    let Rn := (Ioc (0:ℝ) 1).indicator (fun r : ℝ => r^(4-(n:ℝ)/2))
    let P := fun y : Spatial => (B*(1+‖y‖^3))^n
    have hc : -1<(4-(n:ℝ)/2) := by
      have t : (n:ℝ)≤9 := by exact_mod_cast hn
      linarith
    have ir : Integrable Rn R := by
      have oi : IntegrableOn (fun r : ℝ => r^(4-(n:ℝ)/2)) (Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 hc
      have oc : IntegrableOn (fun r : ℝ => r^(4-(n:ℝ)/2)) (Ioc 0 1) := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr oi
      exact (integrable_indicator_iff measurableSet_Ioc).2 (oc.mono_measure Measure.restrict_le_self)
    have ip : Integrable P H := by
      rw [show P = fun y => B^n*((1+‖y‖^3)^n) from funext fun y => mul_pow ..]
      apply Integrable.const_mul _ _
      simp_rw [add_pow,one_pow,←pow_mul,mul_assoc]
      apply integrable_finset_sum
      intro k _
      simpa only [one_mul] using (heat_step_moments hk (3*(n-k))).mul_const (n.choose k:ℝ)
    refine ((ir.const_mul C).mul_prod ip).mono' (meas n).aestronglyMeasurable (.of_forall fun p => ?_)
    have w0 := lattice_heat_chord_nonneg A hV p.1 p.2
    have nW : 0≤p.1^4*ρ p.1*W p^n := mul_nonneg (mul_nonneg (by positivity) (nn _)) (pow_nonneg w0 _)
    rw [Real.norm_of_nonneg nW]
    by_cases pr : p.1∈Ioc (0:ℝ) 1
    · have a := sqrt_pos.mpr pr.1
      have est : W p≤(sqrt p.1)⁻¹*(B*(1+‖p.2‖^3)) := by
        rw [←div_eq_inv_mul,le_div_iff₀ a,mul_comm (W p)]
        exact upper p.1 pr p.2
      have den := (le_abs_self (ρ p.1)).trans (cap _ pr.1)
      have sc := pow_le_pow_left₀ w0 est n
      change p.1^4*ρ p.1*W p^n≤(C*Rn p.1)*P p.2
      rw [mul_pow] at sc
      simp only [Rn,indicator_of_mem pr,P]
      calc
        _ ≤ p.1^4*C*(((sqrt p.1)⁻¹)^n*(B*(1+‖p.2‖^3))^n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left den (by positivity)) sc (pow_nonneg w0 _) (by positivity)
        _ = _ := by
          rw [←radial_moment_factor n pr.1]
          ring
    · have zero : W p=0 := if_neg pr
      simp only [zero,zero_pow ne,mul_zero,Rn,indicator_of_notMem pr,zero_mul,le_refl]
  · intro hyp
    have h := (phi 10).1 hyp
    have fibres := h.swap.prod_right_ae
    have n0 : ∀ᵐ y ∂H, y≠0 := by
      rw [ae_iff]
      have eq : {y : Spatial | ¬y≠0} = {0} := by ext y; simp
      rw [eq]
      simp [H,heatStepLaw,withDensity_apply _ (measurableSet_singleton _)]
    obtain ⟨y,hi,hy⟩ := (fibres.and n0).exists
    have tipPos : 0<neutralTipValue^2/2 := by
      have hh := actual_neutral_tip.1
      positivity
    have rho := tip.eventually_const_lt (show neutralTipValue^2/2 < neutralTipValue^2 by linarith)
    obtain ⟨r₀,hr₀,near⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp ((lower y hy).and rho)
    let a := neutralTipValue^2/2*(b*‖y‖)^10
    have ha : 0<a := mul_pos tipPos (pow_pos (mul_pos hb (norm_pos_iff.mpr hy)) _)
    have hh : IntegrableOn (fun r : ℝ => r^4*ρ r*W (r,y)^10) (Ioo 0 r₀) :=
      hi.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    have val : IntegrableOn (fun r : ℝ => a*r^(-1:ℝ)) (Ioo 0 r₀) := by
      apply hh.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have pair := near hr
      have powlo := pow_le_pow_left₀ (show 0≤b*‖y‖ from by positivity) pair.1 10
      have root : (sqrt r)^10=r^5 := by rw [show (10:ℕ)=2*5 by decide,pow_mul,sq_sqrt hr.1.le]
      rw [mul_pow (sqrt r),root] at powlo
      rw [Real.rpow_neg_one,Real.norm_of_nonneg (mul_nonneg ha.le (inv_nonneg.mpr hr.1.le))]
      rw [←div_eq_mul_inv]
      apply (div_le_iff₀ hr.1).mpr
      dsimp only [a]
      have est := mul_le_mul pair.2.le powlo (by positivity) (nn r)
      change _≤(r^4*ρ r*latticeHeatChord A V r y^10)*r
      convert est using 1
      dsimp only [ρ]
      ring
    have core : IntegrableOn (fun r : ℝ => r^(-1:ℝ)) (Ioo 0 r₀) :=
      (integrable_const_mul_iff ha.ne'.isUnit _).mp val
    exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff hr₀).mp core)

end UV.NeutralTipMaxwell
