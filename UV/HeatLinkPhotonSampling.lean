import UV.ContinueNormalPhotonEnvelope
import UV.ContinueNormalWindingLoop

/-! The two transverse Poisson factors and the massless Schwinger
denominator on the zero-mode-fixed reciprocal four-lattice. -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace UV.HeatLinkMarks

/-- The value at the deleted zero mode is zero by the real division convention. -/
def photon (r : ℝ) (p : OSFourSpace) := exp (-(2*r*‖p‖))/‖p‖^2

private theorem photon_unit_integrable : Integrable (photon 1) := by
  apply (integrable_fun_norm_addHaar (E := OSFourSpace) volume
    (f := fun y => exp (-(2*1*y))/y^2)).mpr
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) (s := 1) (b := 2)
    (by norm_num) le_rfl (by norm_num)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0<x := hx
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,rpow_one,mul_one,neg_mul]
  field_simp

private theorem photon_volume {r : ℝ} (hr : 0<r) :
    Integrable (photon r) ∧ (∫ k, photon r k) = (r^2)⁻¹*(∫ k, photon 1 k) := by
  have he : photon r = fun k => r^2*photon 1 (r • k) := by
    funext k
    rw [photon,photon,norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
    rw [show 2*1*(r*‖k‖)=2*r*‖k‖ by ring,mul_div_assoc',mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]
  rw [he]
  refine ⟨((integrable_comp_smul_iff volume _ hr.ne').mpr photon_unit_integrable).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (photon 1) r (hR := hr.le),
    finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp

private def softPhoton (r : ℝ) (k : OSFourSpace) := exp (-(2*r*‖k‖))/(1+‖k‖)^2

private theorem soft_comparison {r : ℝ} (hr : 0<r) (h1 : r≤1) {R : ℝ} (hR : 0≤R)
    (k x : OSFourSpace) (hx : ‖x‖≤R) :
    softPhoton r k ≤ (exp (2*R)*(1+R)^2)*softPhoton r (k+x) := by
  have ht := (norm_add_le k x).trans (add_le_add_left hx _)
  have he : exp (-(2*r*‖k‖)) ≤ exp (2*R)*exp (-(2*r*‖k+x‖)) := by
    rw [←exp_add,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left ht hr.le,mul_le_of_le_one_left hR h1]
  have hd : ((1+‖k‖)^2)⁻¹ ≤ (1+R)^2*((1+‖k+x‖)^2)⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_eq_div,div_le_iff₀ (by positivity),←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hR (norm_nonneg k)]) 2
  unfold softPhoton
  simp only [div_eq_mul_inv]
  exact (mul_le_mul he hd (by positivity) (by positivity)).trans_eq (by ring)

theorem photon_sampling (b : NormalReciprocalBasis) :
    ∃ B : ℝ, 0≤B ∧ ∀ r : ℝ, 0<r → r≤1 →
      Integrable (photon r) (normalLatticeMeasure b) ∧
      (∫ k, photon r k ∂normalLatticeMeasure b) ≤ B*(r^2)⁻¹ := by
  obtain ⟨R,hR⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  let S := max R 0
  have hS : 0≤S := le_max_right ..
  let C := exp (2*S)*(1+S)^2
  have hC : 0≤C := by dsimp [C]; positivity
  let A := normalCellFactor b C
  obtain ⟨ρ,hρ,hgap⟩ := normal_lattice_mode_gap b
  let K := (1+ρ⁻¹)^2
  have hK : 0≤K := sq_nonneg _
  have hp (r : ℝ) (k : OSFourSpace) : 0 ≤ photon r k := div_nonneg (exp_pos _).le (sq_nonneg _)
  have hI : 0 ≤ ∫ k, photon 1 k := integral_nonneg (hp 1)
  refine ⟨K*A.toReal*(∫ k, photon 1 k),mul_nonneg (mul_nonneg hK ENNReal.toReal_nonneg) hI,?_⟩
  intro r hr h1
  have hs (k) : 0≤softPhoton r k := div_nonneg (exp_pos _).le (sq_nonneg _)
  have hm : Measurable (softPhoton r) := by unfold softPhoton; fun_prop
  have hpM : Measurable (photon r) := by unfold photon; fun_prop
  have hle : ∀ᵐ k ∂(volume : Measure OSFourSpace), softPhoton r k ≤ photon r k := by
    have hn : ∀ᵐ k ∂(volume : Measure OSFourSpace), k ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with k hk
    exact div_le_div_of_nonneg_left (exp_pos _).le (sq_pos_of_pos (norm_pos_iff.mpr hk))
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
  have hv := photon_volume hr
  have hIv := hv.1.mono' hm.aestronglyMeasurable (hle.mono (fun k hk => by rwa [Real.norm_of_nonneg (hs k)]))
  have hμ := normal_integral_from_cell_bound (normalLatticeMeasure b) volume hm hs hIv A (normal_cell_factor_finite b C)
    (normal_lattice_cell_lintegral b C _ (ENNReal.measurable_ofReal.comp hm) (fun k x hx => by
      rw [←ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (soft_comparison hr h1 hS k x ((hR x hx).trans (le_max_left ..)))))
  have onlattice (k : NormalReciprocalLattice b) : photon r k ≤ K*softPhoton r k := by
    by_cases hk : k=0
    · subst k; simp [photon,softPhoton,hK]
    have hg := hgap k hk
    have hd : (1+‖(k:OSFourSpace)‖)^2 ≤ K*‖(k:OSFourSpace)‖^2 := by
      dsimp only [K]
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hratio : 1≤ρ⁻¹*‖(k:OSFourSpace)‖ := by rw [inv_mul_eq_div]; exact (one_le_div hρ).mpr hg
      linarith only [hratio,add_mul (1:ℝ) ρ⁻¹ ‖(k:OSFourSpace)‖,one_mul ‖(k:OSFourSpace)‖]
    unfold photon softPhoton
    rw [←mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos (hρ.trans_le hg)) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans_eq (by ring)
  have he : ∀ᵐ k ∂normalLatticeMeasure b, photon r k ≤ K*softPhoton r k := by
    rw [normalLatticeMeasure,ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_le hpM (measurable_const.mul hm))]
    exact ae_of_all _ onlattice
  have hMaj := hμ.1.const_mul K
  have hi := hMaj.mono' hpM.aestronglyMeasurable (he.mono (fun k hk => by rwa [Real.norm_of_nonneg (hp r k)]))
  refine ⟨hi,(integral_mono_ae hi hMaj he).trans ?_⟩
  rw [integral_const_mul]
  have hh := (integral_mono_ae hIv hv.1 hle).trans_eq hv.2
  exact (mul_le_mul_of_nonneg_left (hμ.2.trans (mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg)) hK).trans_eq (by ring)

end UV.HeatLinkMarks
