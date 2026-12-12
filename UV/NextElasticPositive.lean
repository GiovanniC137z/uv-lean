import UV.NextElasticIntegrated

/-! Strict positivity of the mark integrals and nonremovable rapidity growth
for the forward Coulomb balance. -/
noncomputable section
namespace UV.Elastic
open Real Set Filter MeasureTheory DiracTransfer
open scoped Topology

theorem positive_mark {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hz : f 0 = 1) (hi : IntegrableOn f (Ioi 0)) :
    0 < ∫ t in Ioi (0:ℝ), f t := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) hi).mpr
  have h : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f x :=
    (hf.continuousWithinAt).eventually (lt_mem_nhds (by rw [hz];norm_num))
  have he : (Function.support f ∩ Ioi 0).Nonempty := by
    obtain ⟨x,hx,hp⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨x,hx.ne',hp⟩
  exact ((hf.isOpen_support).inter isOpen_Ioi).measure_pos volume he

theorem mark_pos {L m : ℝ} (hl : 0<L) (hm : 0<m) :
    0 < ∫ t in Ioi (0:ℝ), weight L m t :=
  positive_mark (weight_continuous L m) (fun _ => sq_nonneg _)
    (by simp [weight,lightMark,ballMark_zero]) (weight_integrable hl hm)

theorem recoil_growth {L m : ℝ} (hl : 0<L) (hm : 0<m) :
    Tendsto (fun z => cosh z * difference L m z rawRecoil) atTop atTop := by
  let c := m/(8*π^2)
  have hc : 0<c := by unfold c;positivity
  let I := ∫ t in Ioi (0:ℝ), weight L m t
  let K := ∫ t in Ioi (0:ℝ), weight L m t*correction t
  have hi : 0<I := mark_pos hl hm
  have grow : Tendsto (fun z : ℝ => 2*z*I - |K|) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-|K|) (((tendsto_id : Tendsto (fun x:ℝ => x) atTop atTop).const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_mul_const hi)
  apply tendsto_atTop_mono' _ _ (grow.const_mul_atTop hc)
  filter_upwards [eventually_gt_atTop (0:ℝ), grow.eventually (eventually_ge_atTop 0)] with z hz h
  rw [(integrated_recoil hl hm z).2]
  have hp := cosh_pos z
  have hq := sinh_pos_iff.mpr hz
  have hle : tanh z ≤ 1 := by
    rw [tanh_eq_sinh_div_cosh, div_le_one hp]
    apply (sq_le_sq₀ hq.le hp.le).mp
    linarith [cosh_sq_sub_sinh_sq z]
  have hv : 0<tanh z := by rw [tanh_eq_sinh_div_cosh];exact div_pos hq hp
  refine mul_le_mul ?_ (sub_le_sub_left ((le_abs_self _).trans (recoil_bounded L m z)) _) h (by positivity)
  unfold c
  apply div_le_div_of_nonneg_left hm.le (by positivity)
  exact mul_le_of_le_one_right (by positivity) hle

theorem boost_constant_positive {L m : ℝ} (hl : 0<L) (hm : 0<m) :
    IntegrableOn (fun k : ℝ => lightMark L m (k^2)^2) (Ioi 0) ∧
    0 < π^2/(2*(2*π)^3)*(∫ k in Ioi (0:ℝ), lightMark L m (k^2)^2) := by
  let f := fun k : ℝ => lightMark L m (k^2)^2
  have e (k : ℝ) : f k = weight L m (k^2/(2*m^2)) := by
    unfold weight f
    rw [mul_div_cancel₀ _ (by positivity : 2*m^2≠0)]
  have hc : Continuous f := by
    rw [funext e]
    exact (weight_continuous L m).comp (by fun_prop)
  have i : IntegrableOn f (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
    apply IntegrableOn.union ((hc.integrableOn_Icc (a:=0) (b:=1)).mono_set Ioc_subset_Icc_self)
    obtain ⟨K,hK,b⟩ := weight_tail hl hm
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-8:ℝ)< -1) zero_lt_one).const_mul
      (K*(2*m^2)^4)).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0<t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f t from sq_nonneg _),e,Real.rpow_neg hp.le]
    apply (b _ (by positivity : 0<t^2/(2*m^2))).trans_eq
    norm_num
    field_simp
  exact ⟨i,mul_pos (by positivity) (positive_mark hc (fun _ => sq_nonneg _)
    (by simp [lightMark,ballMark_zero]) i)⟩

/-- The unreduced Ward comparison and the excess of the forward
ordering on an arbitrary phase space. The scalar w includes |F|²/2. -/
theorem ward_integrals {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w r d ρ T M : X → ℝ) (hs : ∀ᵐ x ∂μ, |d x| < r x)
    (hw : ∀ᵐ x ∂μ, T x = -M x+(r x^2-d x^2)/r x^2*ρ x)
    (i : Integrable (fun x => w x*(ρ x/r x^2)) μ)
    (p : Integrable (fun x => w x*(T x/(r x*(r x+d x)))) μ)
    (n : Integrable (fun x => w x*(T x/(r x*(r x-d x)))) μ) :
    let l := ∫ x, w x*(ρ x/r x^2) ∂μ
    let a := ∫ x, w x*(T x/(r x*(r x+d x))) ∂μ
    let b' := ∫ x, w x*(T x/(r x*(r x-d x))) ∂μ
    l-(a+b')/2 = (∫ x, w x*(M x/(r x^2-d x^2)) ∂μ) ∧
    (b'-a)/2 = (∫ x, w x * (d x*T x/(r x*(r x^2-d x^2))) ∂μ) := by
  dsimp only
  constructor
  · rw [←integral_add p n,←integral_div]
    erw [←integral_sub i ((p.add n).div_const 2)]
    simp only [Pi.add_apply]
    apply integral_congr_ae
    filter_upwards [hs,hw] with x hx he
    rw [←UV.LateFinish.recoil_symmetric hx _ _ _ he]
    ring
  · rw [←integral_sub n p,←integral_div]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    have hr := (abs_nonneg _).trans_lt hx
    have ha : 0<r x+d x := by linarith [neg_le_abs (d x)]
    have hb : 0<r x-d x := by linarith [le_abs_self (d x)]
    rw [sq_sub_sq]
    field_simp
    ring

end UV.Elastic
