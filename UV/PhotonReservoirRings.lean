import UV.PhotonReservoirTransfer
import UV.PhotonRadialRings

/-! The moment-matched photon has an absolutely integrable projected
ring at every positive order, including the linear trace. -/
noncomputable section
open Filter Set MeasureTheory Real
namespace UV.PhotonReservoir

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem measured (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (relative μ) := by
  have m : Measurable (continuum μ) := (show StronglyMeasurable (fun p : ℝ×ℝ => (p.1+p.2)⁻¹) from
    (show Measurable (fun p : ℝ×ℝ => (p.1+p.2)⁻¹) by fun_prop).stronglyMeasurable).integral_prod_right'.measurable
  unfold relative photon neutral; fun_prop

/-- A single positive continuum and the matched reference supply the bounds
at both ends of the radial integral. The hard constant is the centered
third moment, with no cutoff on the squared momentum. -/
theorem projected_rings (D : PairData μ) (h₃ : Integrable (fun s : ℝ => s^3) μ) :
    let b := node μ
    let C := ∫ s,s*(s-b)^2 ∂μ
    (∀ X>0, |relative μ X| ≤ 1 ∧ |relative μ X|≤C/X^3) ∧
      ∀ p : ℕ, 0<p → IntegrableOn (fun X : ℝ => X*|relative μ X|^p) (Ioi 0) := by
  intro b C
  have bp := node_pos D
  have hi : Integrable (fun s : ℝ => s*(s-b)^2) μ := by
    have h := (h₃.sub (D.integrable_second.const_mul (2*b))).add (D.integrable_first.const_mul (b^2))
    convert h using 1
    ext; simp only [Pi.add_apply,Pi.sub_apply]; ring
  have bounds (X : ℝ) (hx : 0<X) : |relative μ X|≤1 ∧ |relative μ X|≤C/X^3 := by
    obtain ⟨remainder,sign⟩ := exact_remainder D hx
    have f := (photon_spectrum D (g:=0) ⟨le_rfl,zero_le_one⟩ hx).2.1
    have fp := (inv_pos.mpr hx).trans_le f
    rw [abs_of_nonpos sign]
    constructor
    · have h := (photon_spectrum D (g:=1) ⟨zero_le_one,le_rfl⟩ hx).2.1
      simp only [photon,sub_self,zero_mul,add_zero,one_mul] at h
      unfold relative
      rw [←neg_div,div_le_iff₀ fp,one_mul]
      simp only [photon,sub_zero,one_mul,zero_mul,add_zero]
      linarith only [h,(inv_pos.mpr hx)]
    · let J := ∫ s,defect b X s ∂μ
      have cost : X*J≤C := by
        rw [show X*J=∫ s,X*defect b X s ∂μ from (integral_const_mul ..).symm]
        apply integral_mono_ae ((defect_integrable D hx b).const_mul X) hi
        filter_upwards [D.support_nonneg] with s hs
        dsimp only [defect]
        rw [←mul_div_assoc,div_le_iff₀ (add_pos_of_pos_of_nonneg hx hs)]
        nlinarith only [mul_nonneg (sq_nonneg s) (sq_nonneg (s-b))]
      have rhs : X⁻¹*(-relative μ X)≤J/(X*(X+b)^2) := by
        apply (mul_le_mul_of_nonneg_right f (neg_nonneg.mpr sign)).trans_eq
        change _=J/_
        change photon μ 0 X*relative μ X= -J/(X*(X+b)^2) at remainder
        rw [mul_neg,remainder,neg_div,neg_neg]
      have xp := add_pos hx bp
      have hj := (le_div_iff₀ (mul_pos hx (sq_pos_of_pos xp))).mp rhs
      have simpH : X⁻¹*(-relative μ X)*(X*(X+b)^2)=(-relative μ X)*(X+b)^2 := by field_simp
      rw [simpH] at hj
      have mono := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (le_add_of_nonneg_right bp.le) 2) (neg_nonneg.mpr sign)
      apply (le_div_iff₀ (pow_pos hx 3)).mpr
      calc (-relative μ X)*X^3 = X*((-relative μ X)*X^2) := by ring
           _ ≤ X*J := mul_le_mul_of_nonneg_left (mono.trans hj) hx.le
           _ ≤ _ := cost
  exact ⟨bounds,fun p hp => UV.PhotonRings.integrable_rings (measured μ)
    (fun x hx => (bounds x hx.1).1) (fun x hx => (bounds x (zero_lt_one.trans hx)).2) p hp⟩

/-- The permanent photon pole bounds the interacting/free ratio away from
zero uniformly in momentum and in the entire interpolation interval. -/
theorem transfer_ratio (D : PairData μ) {g X : ℝ} (hg : g∈Icc 0 1) (hx : 0<X) :
    photon μ g X/photon μ 0 X=1+g*relative μ X ∧
      (1+mass μ)⁻¹ ≤ 1+g*relative μ X := by
  obtain ⟨bp,cp,zp,_⟩ := unique_reservoir D
  have f := (photon_spectrum D (g:=0) ⟨le_rfl,zero_le_one⟩ hx).2.1
  have fp := (inv_pos.mpr hx).trans_le f
  have eq : photon μ g X/photon μ 0 X=1+g*relative μ X := by
    apply (div_eq_iff fp.ne').mpr
    unfold relative
    rw [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ fp.ne']
    simp only [photon,sub_zero,one_mul,zero_mul,add_zero]; ring
  refine ⟨eq,?_⟩
  rw [←eq]
  have mp : 0<1+mass μ := by
    have h : 0≤mass μ := integral_nonneg (fun _ => zero_le_one)
    linarith
  have upper : photon μ 0 X≤(1+mass μ)/X := by
    have h := div_le_div_of_nonneg_left cp.le hx (le_add_of_nonneg_right bp.le)
    simp only [photon,sub_zero,one_mul,zero_mul,add_zero,neutral]
    calc X⁻¹+(light μ/X+heavy μ/(X+node μ)) ≤ X⁻¹+(light μ/X+heavy μ/X) := by linarith
         _ = _ := by dsimp [light]; ring
  have lower := (photon_spectrum D hg hx).2.1
  apply (le_div_iff₀ fp).mpr
  calc (1+mass μ)⁻¹*photon μ 0 X ≤ (1+mass μ)⁻¹*((1+mass μ)/X) :=
         mul_le_mul_of_nonneg_left upper (inv_pos.mpr mp).le
       _=X⁻¹ := by field_simp
       _≤_ := lower

/-- At any permitted real interpolation strength, rings of the actual
relative inverse action also have a finite absolute radial integral. -/
theorem inverse_action_rings (D : PairData μ) (h₃ : Integrable (fun s : ℝ => s^3) μ)
    {g : ℝ} (hg : g∈Icc 0 1) (p : ℕ) (hp : 0<p) :
    IntegrableOn (fun X : ℝ => X*|(1+g*relative μ X)⁻¹-1|^p) (Ioi 0) := by
  have H := (projected_rings D h₃).2 p hp
  have mp : 0<1+mass μ := by
    have h : 0≤mass μ := integral_nonneg (fun _ => zero_le_one)
    linarith
  have me : Measurable (fun X : ℝ => X*|(1+g*relative μ X)⁻¹-1|^p) := by
    have := measured μ; fun_prop
  apply (H.const_mul ((1+mass μ)^p)).mono' me.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hx
  change 0<X at hx
  have denom := (transfer_ratio D hg hx).2
  have dp := (inv_pos.mpr mp).trans_le denom
  have inv := inv_anti₀ (inv_pos.mpr mp) denom
  rw [inv_inv] at inv
  have id : (1+g*relative μ X)⁻¹-1= -(g*relative μ X)*(1+g*relative μ X)⁻¹ := by field_simp; ring
  have bound : |(1+g*relative μ X)⁻¹-1| ≤ (1+mass μ)*|relative μ X| := by
    rw [id,abs_mul,abs_neg,abs_mul,abs_of_nonneg hg.1,abs_of_nonneg (inv_pos.mpr dp).le]
    calc _ ≤ |relative μ X| *(1+mass μ) := mul_le_mul
           (mul_le_of_le_one_left (abs_nonneg _) hg.2) inv (inv_pos.mpr dp).le (abs_nonneg _)
         _ = _ := mul_comm ..
  rw [Real.norm_of_nonneg (mul_nonneg hx.le (pow_nonneg (abs_nonneg _) _))]
  calc _ ≤ X*(((1+mass μ)*|relative μ X|)^p) :=
         mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) bound p) hx.le
       _ = _ := by rw [mul_pow]; ring

end UV.PhotonReservoir
