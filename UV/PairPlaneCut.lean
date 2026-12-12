import UV.PairPlaneRim

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

variable {m S ε : ℝ}
abbrev h := bubbleFeynmanWeight
abbrev D := standardBubbleRealDenominator
abbrev win (m S : ℝ) := Ioo (standardBoundaryRootMinus m S) (standardBoundaryRootPlus m S)
def shift (m S ε u : ℝ) : ℂ := ⟨D m S u,h u*ε⟩
def current (d : ℕ) (L m S ε u : ℝ) : ℂ := h u * PhiC d L (shift m S ε u)
def polarization (d : ℕ) (L m S ε : ℝ) : ℂ :=
  (↑(π^2:ℝ):ℂ)⁻¹ * ∫ u in Ioo (0:ℝ) 1, current d L m S ε u
def rho (d : ℕ) (L m S : ℝ) := (1/(2*π^2)) * ∫ u in win m S, h u*b d L (S*h u-m^2)

theorem shift_eq (m S ε u : ℝ) :
    shift m S ε u = (m:ℂ)^2 + h u * (-(S:ℂ) + ε*Complex.I) := by
  apply Complex.ext <;> simp [shift,D,standardBubbleRealDenominator,h,sq,sub_eq_add_neg]

theorem h_pos {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : 0 < h u :=
  mul_pos hu.1 (sub_pos.mpr hu.2)

theorem current_meas (d : ℕ) (L m S ε : ℝ) : Measurable (current d L m S ε) := by
  have he : Measurable (shift m S ε) := by
    simp_rw [show shift m S ε = fun u => (m:ℂ)^2 + h u * (-(S:ℂ)+ ε*Complex.I) from
      funext (shift_eq m S ε)]
    unfold h bubbleFeynmanWeight
    fun_prop
  have hr : Measurable (fun p : ℝ × ℝ => resolvent d L (shift m S ε p.1) p.2) := by
    unfold resolvent; fun_prop
  have hi : Measurable (fun u => ∫ v, resolvent d L (shift m S ε u) v ∂dt) :=
    hr.stronglyMeasurable.integral_prod_right'.measurable
  unfold current PhiC h bubbleFeynmanWeight
  fun_prop

theorem current_int (d : ℕ) (hL : 0 < L) (m S : ℝ) (hε : 0 < ε) :
    IntegrableOn (current d L m S ε) (Ioo 0 1) := by
  apply (integrable_const (mass d L/(2*ε))).mono' (current_meas _ _ _ _ _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hp := h_pos hu
  have hz : 0 < (shift m S ε u).im := mul_pos hp hε
  rw [current,PhiC,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,
    norm_div,norm_one,Complex.norm_ofNat]
  have hh : ‖∫ v, resolvent d L (shift m S ε u) v ∂dt‖ ≤ mass d L/(h u*ε) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← b_mass d hL,←integral_div]
    apply integral_mono_ae (res_int d hL hz).norm ((b_int d hL).integrable.div_const _)
    filter_upwards with v
    rw [resolvent,norm_div,Complex.norm_real,Real.norm_of_nonneg (b_range d L v).1]
    apply div_le_div_of_nonneg_left (b_range d L v).1 (mul_pos hp hε)
    simpa [shift,abs_of_pos (mul_pos hp hε)] using Complex.abs_im_le_norm (shift m S ε u+v)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1/2))
    hp.le).trans_eq (by field_simp)

theorem window_sub (hm : 0 < m) (hs : 4*m^2 < S) : win m S ⊆ Ioo (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := standard_boundary_roots_mem hm hs
  exact Ioo_subset_Ioo h₁.1 h₂.2

theorem absorption (d : ℕ) (hL : 0 < L) (hm : 0 < m) (hs : 4*m^2 < S) :
    Tendsto (fun ε => -(polarization d L m S ε).im/π) (𝓝[>] 0) (𝓝 (rho d L m S)) := by
  let f (ε u : ℝ) := h u*rim d L (D m S u) (h u*ε)
  let q (u : ℝ) := h u*b d L (S*h u-m^2)
  have he (ε u) : f ε u = -(current d L m S ε u).im := by
    simp [current,shift,f,rim]
  have ht : Tendsto (fun ε => ∫ u in Ioo (0:ℝ) 1, f ε u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioo (0:ℝ) 1, (win m S).indicator (fun u => π/2*q u) u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => π) ?_ ?_ (integrable_const _) ?_
    · apply Eventually.of_forall
      intro ε
      rw [show f ε = fun u => -(current d L m S ε u).im from funext (he ε)]
      exact (Complex.continuous_im.measurable.comp (current_meas d L m S ε)).neg.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hp := h_pos hu
      obtain ⟨hn,hb⟩ := PhiC_bound d hL (show 0 < (shift m S ε u).im from mul_pos hp hε)
      have hh : h u ≤ 1 := by linarith [(bubbleFeynmanWeight_bounds (Ioo_subset_Icc_self hu)).2]
      change ‖h u * -(PhiC d L (shift m S ε u)).im‖ ≤ π
      rw [Real.norm_of_nonneg (mul_nonneg hp.le hn)]
      exact (mul_le_of_le_one_left hn hh).trans (by linarith [Complex.arg_le_pi (shift m S ε u),pi_pos])
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae
      (standard_bubble_real_denominator_nonzero_ae hm S)] with u hu hz
    have ht : Tendsto (fun ε => h u*ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (show ContinuousAt (fun x => h u*x) 0 by fun_prop).continuousWithinAt
          (s:=Ioi 0) |>.tendsto
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos (h_pos hu) hε
    have hh := ((rim_limit d hL hz).comp ht).const_mul (h u)
    have hw : D m S u < 0 ↔ u ∈ win m S := standard_boundary_negative_iff hm hs u
    have hd : -D m S u = S*h u-m^2 := by unfold D standardBubbleRealDenominator h; ring
    change Tendsto _ _ (𝓝 ((win m S).indicator _ u))
    convert hh using 2
    change _ = h u * (if D m S u < 0 then π/2*b d L (-D m S u) else 0)
    simp only [hd,hw]
    by_cases hu' : u ∈ win m S <;> simp [hu',q]
    ring
  rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr (window_sub hm hs),
    integral_const_mul] at ht
  have ht' := (ht.const_mul (π^2)⁻¹).div_const π
  rw [show (π^2)⁻¹*(π/2*∫ u in win m S,q u)/π = rho d L m S by change _ = 1/(2*π^2)*(∫ u in win m S, q u); field_simp] at ht'
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp_rw [he,integral_neg]
  have him : (∫ u in Ioo (0:ℝ) 1, (current d L m S ε u).im) =
      (∫ u in Ioo (0:ℝ) 1, current d L m S ε u).im := integral_im (current_int d hL m S hε)
  rw [him,polarization,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

end UV.PairPlane
