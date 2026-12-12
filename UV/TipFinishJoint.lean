import UV.TipFinishExpansion

/-!
Exchange elapsed time with the lifted spatial integration for the actual
radial heat columns.  In particular this exchange is not an assumption
in the stationary argument.
-/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter
open scoped ComplexInnerProductSpace ENNReal Topology Classical
open private weighted weighted_measurable weighted_integrable from UV.TipFinishFibre
open private radial_form_inverse_selfAdjoint cell_coulomb_form_positive from UV.NeutralTipCellCoulombForm
open private UV.SeamResummed.after_cost_bounds UV.SeamResummed.after_cost_measurable from UV.NeutralTipLatticePath

def wilsonFibre (b : CellBasis) (κ e t : ℝ) (z : Spatial) : ℂ :=
  ⟪neutralPreparedMode,neutralCellCoulombHeat b z e t (neutralEndpointColumn b κ e z)⟫

private theorem fibre_path {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t)
    (b : CellBasis) (e : ℝ) {z : Spatial} (hz : z ≠ 0) :
    wilsonFibre b κ e t z = (exp (-(t*neutralFrequency^2)):ℂ) *
        ↑(∫ p,weighted b κ e p z ∂neutralContinuousRadialLaw ht) := by
  obtain ⟨_,cap⟩ := neutral_endpoint_bound b hk e hz
  have mf : Measurable (neutralEndpointWeight b κ e z) :=
    (neutral_endpoint_measurable b hk e).comp measurable_prodMk_right
  exact neutral_cell_radial_fk ht b z e _ mf cap _ (neutral_endpoint_column_ae b hk e hz)

private theorem almost_ne : ∀ᵐ z : Spatial ∂volume, z ≠ 0 := by
  rw [ae_iff]
  simpa only [ne_eq,not_not,Set.setOf_eq_eq_singleton] using (measure_singleton (μ:=volume) (0:Spatial))

theorem wilson_fibre_integrable {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t)
    (b : CellBasis) (e : ℝ) : Integrable (wilsonFibre b κ e t) := by
  letI := neutral_continuous_radial_probability ht
  have i := (weighted_integrable ht hk b e (neutralContinuousRadialLaw ht)).integral_prod_right
  exact (i.ofReal.const_mul (exp (-(t*neutralFrequency^2)):ℂ)).congr
    (almost_ne.mono fun _ hz => (fibre_path hk ht b e hz).symm)

private theorem fibre_measurable {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t)
    (b : CellBasis) (e : ℝ) : Measurable (wilsonFibre b κ e t) := by
  letI := neutral_continuous_radial_probability ht
  have h : Measurable (fun z => ∫ p,weighted b κ e p z ∂neutralContinuousRadialLaw ht) :=
    (weighted_measurable ht hk b e).stronglyMeasurable.integral_prod_left'.measurable
  apply measurable_of_measurable_on_compl_singleton 0
  have eq : {x : Spatial | x ≠ 0}.restrict (wilsonFibre b κ e t) =
      (fun z => (exp (-(t*neutralFrequency^2)):ℂ) *
        ↑(∫ p,weighted b κ e p z ∂neutralContinuousRadialLaw ht)) ∘ Subtype.val :=
    funext fun z => fibre_path hk ht b e z.property
  exact eq.symm ▸ ((Complex.measurable_ofReal.comp h).const_mul _).comp measurable_subtype_coe

private theorem fibre_continuous (b : CellBasis) (κ e : ℝ) (z : Spatial) :
    Continuous (fun t : Ioi (0:ℝ) => wilsonFibre b κ e t z) := by
  let R := neutralCellCoulombInverse b z e
  have sa : IsSelfAdjoint R :=
    radial_form_inverse_selfAdjoint (cell_coulomb_form_positive b z).isSelfAdjoint e
  let F : Ioi (0:ℝ) → C(spectrum ℝ R,ℝ) := fun t =>
    ⟨fun x => inverseHeat t x,
      (expNegInvGlue.contDiff (n:=1)).continuous.comp (continuous_subtype_val.div_const _)⟩
  have cF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (expNegInvGlue.contDiff (n:=1)).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).div
        (continuous_subtype_val.comp continuous_fst) (fun p => p.1.property.ne'))
  have c : Continuous (fun t : Ioi (0:ℝ) => cfc (inverseHeat t) R) := by
    have eq : (fun t : Ioi (0:ℝ) => cfc (inverseHeat t) R) = (cfcHom sa) ∘ F :=
      funext fun t => cfc_apply (inverseHeat t) R sa
        ((expNegInvGlue.contDiff (n:=1)).continuous.comp (continuous_id.div_const _)).continuousOn
    rw [eq]
    exact (cfcHom_continuous sa).comp cF
  exact continuous_const.inner (c.clm_apply continuous_const)

theorem fibre_joint {κ : ℝ} (hk : 0 < κ) (b : CellBasis) (e : ℝ) :
    AEMeasurable (Function.uncurry (wilsonFibre b κ e))
      ((volume.restrict (Ioi 0)).prod volume) := by
  let τ : ℝ → Ioi (0:ℝ) := fun t => ⟨if 0 < t then t else 1,by split <;> simp_all⟩
  have mτ : Measurable τ :=
    (Measurable.ite measurableSet_Ioi measurable_id measurable_const).subtype_mk
  have m := measurable_uncurry_of_continuous_of_measurable
    (u:=fun t : Ioi (0:ℝ) => wilsonFibre b κ e t) (fibre_continuous b κ e)
    (fun t => fibre_measurable hk t.property b e)
  apply (m.comp (mτ.prodMap (measurable_id (α:=Spatial)))).aemeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))] with p hp
  change wilsonFibre b κ e (if 0 < p.1 then p.1 else 1) p.2 = _
  rw [if_pos (show 0 < p.1 from hp)]
  rfl

private theorem fibre_norm {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t) (b : CellBasis) (e : ℝ) :
    (∫ z, ‖wilsonFibre b κ e t z‖) ≤ exp (-(t*neutralFrequency^2)) := by
  letI := neutral_continuous_radial_probability ht
  letI := heat_step_probability hk
  have norm : (∫ z, ‖wilsonFibre b κ e t z‖) =
      (∫ z,wilsonFibre b κ e t z).re := by
    change _ = Complex.reCLM _
    rw [←Complex.reCLM.integral_comp_comm (wilson_fibre_integrable hk ht b e)]
    apply integral_congr_ae
    filter_upwards [almost_ne] with z hz
    have nn : 0 ≤ ∫ p,weighted b κ e p z ∂neutralContinuousRadialLaw ht := by
      apply integral_nonneg
      intro p
      obtain ⟨_,cap⟩ := neutral_endpoint_bound b hk e hz
      exact mul_nonneg (cap _).1 (exp_pos _).le
    rw [fibre_path hk ht b e hz,←Complex.ofReal_mul,Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (exp_pos _).le nn)]
    rfl
  rw [norm]
  unfold wilsonFibre
  rw [neutral_wilson_fibre_transfer ht hk,←Complex.ofReal_mul,
    Complex.ofReal_re]
  apply mul_le_of_le_one_right (exp_pos _).le
  have m : Measurable (fun p : NeutralHopSample t => cellTimedCost b (0,p)) := by
    have mz := (lattice_heat_chord_measurable (reciprocalCell b) (boxVolume b)).comp (@measurable_timedHop t)
    exact (mz.add (UV.SeamResummed.after_cost_measurable ht.le (reciprocalCell b) (boxVolume b))).comp
      measurable_prodMk_left
  have cap (x : NeutralHopSample t) : exp (-(e^2*cellTimedCost b (0,x))) ≤ 1 := by
    have nn : 0 ≤ cellTimedCost b (0,x) := add_nonneg
      (lattice_heat_chord_nonneg _ (box_volume_pos b) _ _)
      ((UV.SeamResummed.after_cost_bounds ht.le (reciprocalCell b)
        (box_volume_pos b)).choose_spec (0,x)).1
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) nn))
  have i : Integrable (fun x => exp (-(e^2*cellTimedCost b (0,x))))
      ((neutralContinuousRadialLaw ht).prod (heatStepLaw κ)) := by
    apply Integrable.of_bound (C:=1) (m.const_mul (e^2)).neg.exp.aestronglyMeasurable
    exact .of_forall fun x => (Real.norm_of_nonneg (exp_pos _).le).trans_le (cap x)
  simpa using integral_mono i (integrable_const (1:ℝ)) cap

/-- The pair energy shifts the vacuum by 2m. -/
def pairShift (m : ℝ) := neutralFrequency^2-2*m

def shiftedFibre (b : CellBasis) (κ m e t : ℝ) (z : Spatial) : ℂ :=
  (exp (pairShift m*t):ℂ)*wilsonFibre b κ e t z

theorem shifted_fibre_joint_integrable {m κ : ℝ} (hm : 0 < m) (hk : 0 < κ)
    (b : CellBasis) (e : ℝ) :
    Integrable (Function.uncurry (shiftedFibre b κ m e))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have ms : Measurable (fun q : ℝ × Spatial => (exp (pairShift m*q.1):ℂ)) := by fun_prop
  have mj : AEStronglyMeasurable (Function.uncurry (shiftedFibre b κ m e))
      ((volume.restrict (Ioi 0)).prod volume) :=
    (ms.aemeasurable.mul (fibre_joint hk b e)).aestronglyMeasurable
  apply (integrable_prod_iff mj).mpr
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      (wilson_fibre_integrable hk ht b e).const_mul (exp (pairShift m*t):ℂ),?_⟩
  have mg := integrableOn_exp_mul_Ioi (a:=-(2*m)) (neg_lt_zero.mpr (by positivity)) 0
  apply Integrable.mono' mg mj.norm.integral_prod_right'
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Function.uncurry,shiftedFibre,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (fibre_norm hk ht b e) (exp_pos _).le).trans
  rw [←exp_add]
  exact le_of_eq (congrArg exp (by unfold pairShift; ring))

/-- The reduced one-pair matrix element, integrated in lifted displacement
after the constant spatial waves have been unfolded. -/
def neutralPairResolventEntry (b : CellBasis) (κ m e : ℝ) : ℂ :=
  ∫ z : Spatial, ⟪neutralPreparedMode, reducedPairResolvent
    (neutralCellCoulombInverse b z e) (pairShift m) (neutralEndpointColumn b κ e z)⟫

theorem neutral_pair_resolvent_exchange {m κ : ℝ} (hm : 0 < m) (hk : 0 < κ)
    (b : CellBasis) (e : ℝ)
    (gap : ∀ z, InversePairGap (neutralCellCoulombInverse b z e) (pairShift m) m) :
    neutralPairResolventEntry b κ m e =
      ∫ t in Ioi 0,(exp (pairShift m*t):ℂ)*∫ z,wilsonFibre b κ e t z := by
  simp_rw [←integral_const_mul]
  change neutralPairResolventEntry b κ m e = ∫ t in Ioi 0, ∫ z, shiftedFibre b κ m e t z
  rw [integral_integral_swap (shifted_fibre_joint_integrable hm hk b e)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => reduced_pair_heat_pairing hm
    (radial_form_inverse_selfAdjoint (cell_coulomb_form_positive b z).isSelfAdjoint e)
    (gap z) _ _

end UV.OpticalPairVolume
