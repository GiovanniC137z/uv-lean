import UV.HeatLinkDeterminantIntegral
import Mathlib.MeasureTheory.Function.Floor

/-! Exact reciprocal-cell sampling for an arbitrary full four-dimensional
lattice. Its covolume and the fourth power of the cell scale are retained
in the logarithmic determinant limit. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace UV.HeatLinkDeterminant

def sample (b : NormalReciprocalBasis) (h : ℝ) (y : OSFourSpace) :=
  h • (ZSpan.floor b (h⁻¹ • y) : OSFourSpace)

theorem sample_measurable (b : NormalReciprocalBasis) (h : ℝ) : Measurable (sample b h) := by
  have hf : Measurable (fun x : OSFourSpace => (ZSpan.floor b x : OSFourSpace)) := by
    simp only [ZSpan.floor,Submodule.coe_sum,Submodule.coe_smul_of_tower,Module.Basis.restrictScalars_apply]
    apply Finset.measurable_sum
    intro i _
    have hp := (b.coord i).continuous_of_finiteDimensional.measurable.floor
    exact (measurable_of_countable (fun z : ℤ => z • b i)).comp hp
  exact measurable_const.smul (hf.comp (measurable_const.smul measurable_id))

theorem sample_displacement (b : NormalReciprocalBasis) :
    ∃ R : ℝ, 0≤R ∧ ∀ h : ℝ, 0<h → ∀ y, ‖sample b h y-y‖ ≤ h*R := by
  obtain ⟨R,hR⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  refine ⟨max R 0, le_max_right .., fun h hh y => ?_⟩
  have eq : y-sample b h y = h • ZSpan.fract b (h⁻¹ • y) := by
    rw [ZSpan.fract_apply,smul_sub,smul_smul,mul_inv_cancel₀ hh.ne',one_smul]; rfl
  rw [norm_sub_rev,eq,norm_smul,Real.norm_of_nonneg hh.le]
  exact mul_le_mul_of_nonneg_left ((hR _ (ZSpan.fract_mem_fundamentalDomain b (h⁻¹ • y))).trans (le_max_left ..)) hh.le

private theorem floor_cell (b : NormalReciprocalBasis) (k : NormalReciprocalLattice b)
    {x : OSFourSpace} (hx : x ∈ ZSpan.fundamentalDomain b) :
    (ZSpan.floor b ((k:OSFourSpace)+x) : OSFourSpace) = k := by
  have h := (ZSpan.fract_zSpan_add b x k.property).trans (ZSpan.fract_eq_self.mpr hx)
  rw [ZSpan.fract_apply] at h
  exact by abel_nf at h ⊢; linear_combination (norm := abel) -h

theorem cell_integral (b : NormalReciprocalBasis) {h : ℝ} (hh : 0<h) (f : OSFourSpace → ℝ)
    (hi : Integrable (fun y => f (sample b h y))) :
    (∫ y, f (sample b h y)) = h^4*volume.real (ZSpan.fundamentalDomain b)*
      ∑' k : NormalReciprocalLattice b, f (h • (k:OSFourSpace)) := by
  let g := fun x : OSFourSpace => f (h • (ZSpan.floor b x : OSFourSpace))
  have hi' : Integrable g := (integrable_comp_smul_iff volume g (inv_ne_zero hh.ne')).mp hi
  letI : MeasurableVAdd (NormalReciprocalLattice b) OSFourSpace :=
    inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup OSFourSpace)
  letI : VAddInvariantMeasure (NormalReciprocalLattice b) OSFourSpace volume :=
    inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup OSFourSpace volume)
  have hcell (k : NormalReciprocalLattice b) : (∫ x in ZSpan.fundamentalDomain b, g (k+ᵥx)) =
      volume.real (ZSpan.fundamentalDomain b)*f (h • (k:OSFourSpace)) := by
    rw [←smul_eq_mul,←setIntegral_const]
    apply setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet b)
    intro x hx
    change f (h • (ZSpan.floor b ((k:OSFourSpace)+x) : OSFourSpace)) = _
    rw [floor_cell b k hx]
  change (∫ y, g (h⁻¹ • y)) = _
  rw [Measure.integral_comp_inv_smul volume g h,(ZSpan.isAddFundamentalDomain b volume).integral_eq_tsum'' g hi']
  simp only [hcell,tsum_mul_left,finrank_euclideanSpace,Fintype.card_fin,abs_of_nonneg (pow_nonneg hh.le _),smul_eq_mul,mul_assoc]

theorem lattice_profile_limit (b : NormalReciprocalBasis) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {L h : ι → ℝ} (hL : Tendsto L l atTop)
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l, 0<h i) :
    Tendsto (fun i => (h i)^4*volume.real (ZSpan.fundamentalDomain b)*
      ∑' k : NormalReciprocalLattice b, profile (L i) (‖h i • (k:OSFourSpace)‖^2))
      l (𝓝 (π^2/6)) := by
  obtain ⟨R,_,hR⟩ := sample_displacement b
  have hδ : Tendsto (fun i => h i*R) l (𝓝 0) := by simpa using hh.mul_const R
  have lim := profile_integral_limit (fun i => sample b (h i)) (fun i => sample_measurable ..)
    hL hδ (hpos.mono fun i hi => hR _ hi)
  rw [profile_integral_value] at lim
  apply lim.congr'
  filter_upwards [hpos,hL.eventually_ge_atTop 1,hδ.eventually_lt_const zero_lt_one] with i hi hL' hs
  apply cell_integral b hi (fun y => profile (L i) (‖y‖^2))
  apply (normal_packet_weight_integrable.const_mul ((24*exp 1+10)*3^6)).mono'
  · exact (by unfold profile; have := sample_measurable b (h i); fun_prop :
      Measurable (fun y => profile (L i) (‖sample b (h i) y‖^2))).aestronglyMeasurable
  · refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (profile_nonneg (zero_lt_one.trans_le hL') (sq_nonneg _))]
    exact profile_packet hL' _ _ ((hR _ hi y).trans hs.le)

end UV.HeatLinkDeterminant
