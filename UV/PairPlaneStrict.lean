import UV.PairPlaneAngle
import UV.PairPlaneCut

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

theorem positive_integral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x ∈ Ioo a b, 0 ≤ f x) {x : ℝ} (hx : x ∈ Icc a b) (hp : 0 < f x) :
    0 < ∫ u in Ioo a b, f u := by
  have h : 0 ≤ᶠ[ae (volume.restrict (Ioo a b))] f :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu => hn u hu
  refine lt_of_le_of_ne (integral_nonneg_of_ae h) ?_
  intro he
  have hi : IntegrableOn f (Ioo a b) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc (a:=a) (b:=b))).mono_set Ioo_subset_Icc_self
  have hh := (integral_eq_zero_iff_of_nonneg_ae h hi).mp he.symm
  rw [restrict_Ioo_eq_restrict_Icc] at hh
  exact hp.ne' (Measure.eqOn_Icc_of_ae_eq volume hab.ne hh hf.continuousOn
    continuousOn_const hx)

theorem J0_lt_one (hx : 0 < x) : J0 x < 1 := by
  let y := min 1 x
  have hy : 0 < y := lt_min one_pos hx
  have hq : y/x ≤ 1 := (div_le_one hx).mpr (min_le_right _ _)
  have hq' : -1 ≤ y/x := by linarith [show 0 < y/x by positivity]
  have hat : arccos (y/x) ∈ Icc 0 (2*π) := ⟨arccos_nonneg _,(arccos_le_pi _).trans (by linarith [pi_pos])⟩
  have hc : Continuous (fun θ => cos (x*cos θ)) := by fun_prop
  have hf := positive_integral (by positivity : 0 < 2*π) (continuous_const.sub hc)
    (fun _ _ => sub_nonneg.mpr (cos_le_one _)) hat (by
      rw [cos_arccos hq' hq,mul_div_cancel₀ _ hx.ne',sub_pos]
      simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl
        ((min_le_left (1:ℝ) x).trans (by linarith [pi_gt_three])) hy)
  rw [integral_sub (integrable_const _) ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self),setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,
    sub_zero,max_eq_left (by positivity),mul_one,←integral_Ioc_eq_integral_Ioo] at hf
  rw [J0,inv_mul_lt_iff₀ (by positivity),mul_one]
  exact sub_pos.mp hf

theorem b_lt_one (d : ℕ) (hL : 0 < L) {v : ℝ} (hv : 0 < v) : b d L v < 1 := by
  apply lt_of_le_of_ne (b_range d L v).2
  intro h
  let f (p : Y d × Y d) := J0 (sep L p * √v)
  have hf : (∫ p, f p ∂pair d) = 1 := (J0_pair d L hv.le).trans h
  have hi : Integrable f (pair d) := by
    by_contra hn
    exact one_ne_zero (hf.symm.trans (integral_undef hn))
  have ha : ∀ᵐ p ∂pair d, f p < 1 :=
    (sep_pos_ae d hL).mono fun p hp => J0_lt_one (mul_pos hp (sqrt_pos.mpr hv))
  have hz : (∫ p, 1-f p ∂pair d) = 0 := by
    rw [integral_sub (integrable_const _) hi,hf]
    simp
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (ha.mono (fun _ hp => (sub_pos.mpr hp).le)) ((integrable_const (1:ℝ)).sub hi)).mp hz
  obtain ⟨p,hp,hq⟩ := (ha.and he).exists
  exact (sub_pos.mpr hp).ne' hq


variable {m S : ℝ}

theorem rho_strict (d : ℕ) (hL : 0 < L) (hm : 0 < m) (hs : 4*m^2 < S) :
    0 < rho d L m S ∧ rho d L m S < standardBoundaryBeta m S*(1+2*m^2/S)/(12*π^2) := by
  let a := standardBoundaryRootMinus m S
  let c := standardBoundaryRootPlus m S
  have hS : 0 < S := by linarith [sq_nonneg m]
  have hβ : 0 < standardBoundaryBeta m S :=
    sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hS).mpr hs))
  have hac : a < c := by unfold a c standardBoundaryRootMinus standardBoundaryRootPlus; linarith
  let f (u : ℝ) := h u * b d L (S*h u-m^2)
  have hh : Continuous h := by unfold h bubbleFeynmanWeight; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have he : S*h a = m^2 := by
    have hd := standard_boundary_denominator_factor hm hs a
    change m^2-h a*S = S*(a-a)*(a-c) at hd
    rw [_root_.sub_self,mul_zero,zero_mul] at hd
    linarith
  have hp : 0 < h a := pos_of_mul_pos_right (he.symm ▸ sq_pos_of_pos hm : 0 < S*h a) hS.le
  have hpos : 0 < ∫ u in win m S, f u := by
    apply positive_integral hac hf _ (left_mem_Icc.mpr hac.le)
    · unfold f
      rw [he,_root_.sub_self,b_zero,mul_one]
      exact hp
    exact fun u hu => mul_nonneg (h_pos (window_sub hm hs hu)).le (b_range d L _).1
  have hg (u : ℝ) (hu : u ∈ win m S) : 0 < h u - f u := by
    have hw : m^2-h u*S < 0 := (standard_boundary_negative_iff hm hs u).mpr hu
    exact sub_pos.mpr (mul_lt_of_lt_one_right (h_pos (window_sub hm hs hu))
      (b_lt_one d hL (by linarith : 0 < S*h u-m^2)))
  obtain ⟨u,hu,hv⟩ := exists_between hac
  have gap : 0 < ∫ x in win m S, h x - f x := positive_integral hac (hh.sub hf)
    (fun x hx => (hg x hx).le) (Ioo_subset_Icc_self (show u ∈ Ioo a c from ⟨hu,hv⟩)) (hg u ⟨hu,hv⟩)
  have ic {g : ℝ → ℝ} (hc : Continuous g) : IntegrableOn g (win m S) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc (a:=a) (b:=c))).mono_set Ioo_subset_Icc_self
  rw [integral_sub (ic hh) (ic hf)] at gap
  change 0 < 1/(2*π^2)*(∫ x in win m S,f x) ∧ 1/(2*π^2)*(∫ x in win m S,f x) < _
  refine ⟨mul_pos (by positivity) hpos, (mul_lt_mul_of_pos_left (sub_pos.mp gap)
    (by positivity : (0:ℝ) < 1/(2*π^2))).trans_eq ?_⟩
  rw [qed_reference_cut_weight_integral hm hs]
  ring

end UV.PairPlane
