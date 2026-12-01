import UV.NeutralTipChargeTail
import UV.AlternatingExp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Abelian step in the neutral one-hop charge asymptotic. The logarithmic
term comes from the continuous range of scales between one and the inverse
squared charge. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UV.NeutralTipCharge

/-- The degree-n Taylor polynomial of exp(-s) at zero. -/
def laplacePoly (n : ℕ) (s : ℝ) := ∑ k ∈ Finset.range (n+1), (-s)^k/(k.factorial : ℝ)

private def g (s : ℝ) := laplacePoly 8 s - exp (-s)
private def kernel (s : ℝ) := g s/s^9

private theorem poly_cont (n : ℕ) : Continuous (laplacePoly n) := by
  unfold laplacePoly
  fun_prop

private theorem g_cont : Continuous g := (poly_cont _).sub (continuous_exp.comp continuous_neg)

private theorem g_bounds {s : ℝ} (hs : 0≤s) :
    0 ≤ g s ∧ g s ≤ s^9/362880 ∧ g s ≤ s^8/40320 ∧
      s^9/362880-g s ≤ s^10/3628800 := by
  have h8 := UV.exp_neg_signed_taylor_remainder hs 8
  have h9 := UV.exp_neg_signed_taylor_remainder hs 9
  have h7 := (UV.exp_neg_signed_taylor_remainder hs 7).1
  change 0 ≤ (-1:ℝ)^(8+1)*(exp (-s)-laplacePoly 8 s) ∧
    (-1:ℝ)^(8+1)*(exp (-s)-laplacePoly 8 s) ≤ s^(8+1)/((8+1:ℕ).factorial:ℝ) at h8
  change 0 ≤ (-1:ℝ)^(9+1)*(exp (-s)-laplacePoly 9 s) ∧
    (-1:ℝ)^(9+1)*(exp (-s)-laplacePoly 9 s) ≤ s^(9+1)/((9+1:ℕ).factorial:ℝ) at h9
  change 0 ≤ (-1:ℝ)^(7+1)*(exp (-s)-laplacePoly 7 s) at h7
  have e9 : laplacePoly 9 s = laplacePoly 8 s - s^9/362880 := by
    unfold laplacePoly
    rw [Finset.sum_range_succ]
    norm_num [Nat.factorial]
    ring
  have e8 : laplacePoly 8 s = laplacePoly 7 s + s^8/40320 := by
    unfold laplacePoly
    rw [Finset.sum_range_succ]
    norm_num [Nat.factorial]
  norm_num [Nat.factorial] at h7 h8 h9
  dsimp [g]
  refine ⟨by linarith [h8.1],by linarith [h8.2],by linarith,by linarith [h9.2]⟩

private theorem kernel_bounds {s : ℝ} (hs : 0<s) :
    0≤kernel s ∧ kernel s ≤ 1/362880 ∧ kernel s ≤ 1/(40320*s) ∧
      1/362880-kernel s ≤ s/3628800 := by
  obtain ⟨a,b,c,d⟩ := g_bounds hs.le
  have pos := pow_pos hs 9
  dsimp [kernel]
  refine ⟨div_nonneg a pos.le,(div_le_iff₀ pos).mpr (by linarith),?_,?_⟩
  · apply (div_le_div_iff₀ pos (by positivity)).mpr
    calc
      _ ≤ (s^8/40320)*(40320*s) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = _ := by ring
  · apply (sub_le_iff_le_add).mpr
    have H : 1/362880-s/3628800 ≤ g s/s^9 := by
      apply (le_div_iff₀ pos).mpr
      linarith [show (1/362880-s/3628800)*s^9 = s^9/362880-s^10/3628800 by ring]
    linarith

private theorem kernel_tip : Tendsto kernel (𝓝[>] (0:ℝ)) (𝓝 (1/362880)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun s : ℝ => 1/362880-s/3628800) (h := fun _ => 1/362880)
  · simpa using (tendsto_const_nhds (x := (1/362880:ℝ))).sub
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const 3628800)
  · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    linarith [(kernel_bounds hs).2.2.2]
  · filter_upwards [self_mem_nhdsWithin] with s hs using (kernel_bounds hs).2.1

private theorem signed_primitive (u : ℝ) (y : ℝ) :
    (∫ t in (0:ℝ)..y, u*g (u*t)) = exp (-(u*y)) - laplacePoly 9 (u*y) := by
  have hd (t : ℝ) : HasDerivAt (fun s => exp (-s) - laplacePoly 9 s) (g t) t := by
    have hp := HasDerivAt.fun_sum (u := Finset.range (9+1)) fun k _ =>
      (((hasDerivAt_id t).neg.pow k).div_const (k.factorial:ℝ))
    apply (((hasDerivAt_id t).neg.exp).sub hp).congr_deriv
    dsimp [g,laplacePoly]
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  have hd' (t : ℝ) := (hd (u*t)).comp t ((hasDerivAt_id t).const_mul u)
  have intg : IntervalIntegrable (fun t => u*g (u*t)) volume 0 y := (continuous_const.mul (g_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable
    (μ := volume) (0:ℝ) y
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := y)
    (fun t _ => (hd' t).congr_deriv (show g (u*t)*(u*1)=u*g (u*t) by ring)) intg
  simpa [laplacePoly,Finset.sum_range_succ'] using eq


private theorem tail_layercake {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → ℝ} (hA : Measurable A) (hpos : ∀ ω, 0≤A ω) {u : ℝ} (hu : 0<u) :
    (∫ ω, (exp (-(u*A ω))-laplacePoly 9 (u*A ω)) ∂μ) =
      ∫ t in Ioi 0, (u*g (u*t))*μ.real {ω | t<A ω} := by
  have cg : Continuous (fun t : ℝ => u*g (u*t)) :=
    continuous_const.mul (g_cont.comp (continuous_const.mul continuous_id))
  have eq := lintegral_comp_eq_lintegral_meas_lt_mul (f := A) (g := fun t => u*g (u*t)) μ
    (Eventually.of_forall hpos) hA.aemeasurable (fun t _ => cg.intervalIntegrable ..)
    (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
        exact mul_nonneg hu.le (g_bounds (mul_nonneg hu.le ht.le)).1)
  simp_rw [signed_primitive] at eq
  have mT : Measurable (fun t : ℝ => μ {ω | t<A ω}) :=
    Antitone.measurable (fun _ _ h => measure_mono (fun _ hk => lt_of_le_of_lt h hk))
  have hp : ∀ᵐ ω ∂μ, 0 ≤ exp (-(u*A ω))-laplacePoly 9 (u*A ω) := by
    refine Eventually.of_forall fun ω => ?_
    have b := (UV.exp_neg_signed_taylor_remainder (mul_nonneg hu.le (hpos ω)) 9).1
    simpa only [show (9:ℕ)+1=10 by decide,show (-1:ℝ)^10=1 by norm_num,one_mul,laplacePoly] using b
  rw [integral_eq_lintegral_of_nonneg_ae hp
    (((measurable_const.mul hA).neg.exp.sub ((poly_cont 9).measurable.comp (measurable_const.mul hA))).aestronglyMeasurable),eq]
  have hn : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ (u*g (u*t))*μ.real {ω | t<A ω} := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg hu.le (g_bounds (mul_nonneg hu.le ht.le)).1) ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hn ((cg.measurable.mul mT.ennreal_toReal).aestronglyMeasurable)]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [ENNReal.ofReal_mul (mul_nonneg hu.le (g_bounds (mul_nonneg hu.le ht.le)).1)]
  simp [measureReal_def,mul_comm]

private def scaleKernel (T : ℝ → ℝ) (w v : ℝ) :=
  kernel (exp (w*(v-1))) * ((exp (w*v))^10 * T (exp (w*v)))

private theorem log_change (T : ℝ → ℝ) {w : ℝ} (hw : 0<w) :
    (∫ t in Ioi 0, (exp (-w)*g (exp (-w)*t))*T t) / (exp (-w)^10*w) =
      ∫ v : ℝ, scaleKernel T w v := by
  let f (v : ℝ) := exp (w*v)
  have hf (v : ℝ) : HasDerivAt f (f v*w) v := by
    simpa [f] using (((hasDerivAt_id v).const_mul w).exp)
  have mono : StrictMono f := fun _ _ h => exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hw)
  have image : f '' univ = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨v,_,rfl⟩; exact exp_pos _
    · intro ht
      refine ⟨log t/w, trivial, ?_⟩
      dsimp [f]
      rw [show w*(log t/w)=log t by field_simp, exp_log ht]
  have ch := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun v _ => (hf v).hasDerivWithinAt)
    mono.injective.injOn (fun t => (exp (-w)*g (exp (-w)*t))*T t)
  rw [image,setIntegral_univ] at ch
  rw [ch,←integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  dsimp only [f,scaleKernel,kernel,smul_eq_mul]
  rw [abs_of_pos (mul_pos (exp_pos _) hw),show exp (w*(v-1))=exp (-w)*exp (w*v) by rw [←exp_add]; congr 1; ring]
  field_simp

private theorem tail_envelope_integrable (B : ℝ) : Integrable (fun v : ℝ =>
    if v≤0 then exp v else if v≤1 then B else B*exp 1*exp (-v)) := by
  let Q (v : ℝ) := if v≤0 then exp v else if v≤1 then B else B*exp 1*exp (-v)
  have a : IntegrableOn Q (Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun (fun v hv => by simp [Q,mem_Iic.mp hv]) measurableSet_Iic
  have b : IntegrableOn Q (Ioc 0 1) :=
    (integrableOn_const (μ := (volume : Measure ℝ)) (C := B) (s := Ioc (0:ℝ) 1) (by simp)).congr_fun
      (fun v hv => by simp [Q,not_le.mpr hv.1,hv.2]) measurableSet_Ioc
  have c0 : IntegrableOn (fun v : ℝ => B*exp 1*exp (-v)) (Ioi 1) :=
    (integrableOn_exp_neg_Ioi 1).const_mul _
  have c : IntegrableOn Q (Ioi 1) := c0.congr_fun (fun v hv => by
    have h : 1<v := hv
    simp [Q,not_le.mpr (zero_lt_one.trans h), not_le.mpr h]) measurableSet_Ioi
  have pos : IntegrableOn Q (Ioi 0) := (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)) ▸ (integrableOn_union.mpr ⟨b,c⟩)
  exact integrableOn_univ.mp ((Iic_union_Ioi (a := (0:ℝ))) ▸ (integrableOn_union.mpr ⟨a,pos⟩))


private theorem scaled_tail_bound (T : ℝ → ℝ) (hT : ∀ t, T t ≤ 1) {D : ℝ}
    (hlim : Tendsto (fun t : ℝ => t^10*T t) atTop (𝓝 D)) :
    ∃ B : ℝ, 0≤B ∧ ∀ t, 0≤t → t^10*T t ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (lt_add_one D)))
  let B := max ((max 1 N)^10) (D+1)
  have npos : 0<max 1 N := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0≤B := (pow_nonneg npos.le 10).trans (le_max_left ..)
  have big (t : ℝ) (ht : 0≤t) : t^10*T t ≤ B := by
    rcases le_or_gt N t with h | h
    · exact (hN t h).le.trans (le_max_right _ _)
    · calc
        _ ≤ t^10*1 := mul_le_mul_of_nonneg_left (hT _) (pow_nonneg ht _)
        _ ≤ B := by rw [mul_one]; exact (pow_le_pow_left₀ ht (h.le.trans (le_max_right ..)) 10).trans (le_max_left ..)
  exact ⟨B,hB,big⟩

private theorem log_kernel_limit (T : ℝ → ℝ) (mT : Measurable T)
    (hT : ∀ t, 0 ≤ T t ∧ T t ≤ 1) {D : ℝ}
    (hlim : Tendsto (fun t : ℝ => t^10*T t) atTop (𝓝 D)) :
    Tendsto (fun w : ℝ => ∫ v : ℝ, scaleKernel T w v) atTop (𝓝 (D/362880)) := by
  obtain ⟨B,hB,big⟩ := scaled_tail_bound T (fun t => (hT t).2) hlim
  have small0 (w v : ℝ) : 0 ≤ scaleKernel T w v :=
    mul_nonneg (kernel_bounds (exp_pos _)).1 (mul_nonneg (by positivity) (hT _).1)
  have soft_bound (w v : ℝ) : scaleKernel T w v ≤ exp (w*v)^10 := by
    obtain ⟨_,hk,_,_⟩ := kernel_bounds (exp_pos (w*(v-1)))
    simpa using (mul_le_mul (hk.trans (by norm_num : (1/362880:ℝ)≤1))
      (mul_le_of_le_one_right (by positivity : 0≤exp (w*v)^10) (hT _).2)
      (mul_nonneg (by positivity) (hT _).1) zero_le_one)
  have middle_bound (w v : ℝ) : scaleKernel T w v ≤ B := by
    exact (mul_le_mul (le_trans (kernel_bounds (exp_pos _)).2.1 (by norm_num : (1/362880:ℝ)≤1))
      (big _ (exp_pos _).le) (mul_nonneg (by positivity) (hT _).1) zero_le_one).trans_eq (one_mul B)
  have hard_bound (w v : ℝ) : scaleKernel T w v ≤ B*exp (-(w*(v-1))) := by
    have e := exp_pos (w*(v-1))
    have k : kernel (exp (w*(v-1))) ≤ (exp (w*(v-1)))⁻¹ := by
      apply (kernel_bounds e).2.2.1.trans
      rw [←one_div]
      apply one_div_le_one_div_of_le e
      nlinarith
    rw [exp_neg,mul_comm B]
    exact mul_le_mul k (big _ (exp_pos _).le) (mul_nonneg (by positivity) (hT _).1) (inv_pos.mpr e).le
  let target := (Ioo (0:ℝ) 1).indicator (fun _ => D/362880)
  have h : Tendsto (fun w => ∫ v : ℝ, scaleKernel T w v) atTop (𝓝 (∫ v : ℝ, target v)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun v : ℝ => if v≤0 then exp v else if v≤1 then B else B*exp 1*exp (-v))
    · apply Eventually.of_forall
      intro w
      have mk : Measurable kernel := g_cont.measurable.div (measurable_id.pow_const _)
      unfold scaleKernel
      exact ((mk.comp (by fun_prop)).mul ((by fun_prop : Measurable (fun v : ℝ => exp (w*v)^10)).mul
        (mT.comp (by fun_prop)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with w hw
      refine Eventually.of_forall fun v => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (small0 ..)]
      by_cases hv : v≤0
      · rw [if_pos hv]
        apply (soft_bound w v).trans
        rw [←Real.exp_nat_mul]
        apply exp_le_exp.mpr
        norm_num
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw) hv]
      · rw [if_neg hv]
        by_cases h1 : v≤1
        · rw [if_pos h1]; exact middle_bound w v
        · rw [if_neg h1,mul_assoc,←exp_add]
          apply (hard_bound w v).trans
          apply mul_le_mul_of_nonneg_left _ hB
          apply exp_le_exp.mpr
          nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (le_of_not_ge h1))]
    · exact tail_envelope_integrable B
    · have except (a : ℝ) : ∀ᵐ v : ℝ, v≠a := by
        rw [ae_iff]; simpa only [not_not,Set.setOf_eq_eq_singleton] using (measure_singleton (μ := volume) a)
      filter_upwards [except 0,except 1] with v hv0 hv1
      have exp0 {a : ℝ} (ha : a<0) : Tendsto (fun w : ℝ => exp (w*a)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg ha)
      rcases lt_or_gt_of_ne hv0 with hneg | hpos
      · have nt : v ∉ Ioo (0:ℝ) 1 := fun h => (not_lt.mpr hneg.le) h.1
        rw [show target v = 0 by simp [target,nt]]
        apply squeeze_zero (fun _ => small0 _ _) (fun _ => soft_bound _ _)
        simpa using (exp0 hneg).pow 10
      · rcases lt_or_gt_of_ne hv1 with hm | hm
        · have mem : v ∈ Ioo (0:ℝ) 1 := ⟨hpos,hm⟩
          rw [show target v=D/362880 by simp [target,mem]]
          have q : Tendsto (fun w : ℝ => exp (w*(v-1))) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨exp0 (sub_neg.mpr hm), Eventually.of_forall (fun _ => exp_pos _)⟩
          have t : Tendsto (fun w : ℝ => exp (w*v)) atTop atTop :=
            tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hpos)
          convert (kernel_tip.comp q).mul (hlim.comp t) using 1
          congr 1
          ring
        · have nt : v ∉ Ioo (0:ℝ) 1 := fun h => (not_lt.mpr hm.le) h.2
          rw [show target v=0 by simp [target,nt]]
          apply squeeze_zero (fun _ => small0 _ _) (fun _ => hard_bound _ _)
          simpa only [mul_neg,mul_zero] using (exp0 (neg_neg_of_pos (sub_pos.mpr hm))).const_mul B
  have target_int : (∫ v : ℝ, target v) = D/362880 := by
    dsimp only [target]
    rw [integral_indicator_const _ measurableSet_Ioo]
    simp [Real.volume_real_Ioo]
  rwa [target_int] at h

/-- A positive random variable with a tenth-order power-law tail has the
printed logarithmic correction to its finite, degree-nine exponential
remainder. This includes the exact sign and factorial. -/
theorem laplace_log_remainder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hpos : ∀ ω, 0≤A ω)
    {D : ℝ} (hlim : Tendsto (fun t : ℝ => t^10 * μ.real {ω | t<A ω}) atTop (𝓝 D)) :
    Tendsto (fun u : ℝ =>
      (∫ ω, (exp (-(u*A ω))-laplacePoly 9 (u*A ω)) ∂μ) / (u^10*log (1/u)))
      (𝓝[>] 0) (𝓝 (D/(Nat.factorial 9:ℝ))) := by
  let T (t : ℝ) := μ.real {ω | t<A ω}
  have m : Measurable (fun t : ℝ => μ {ω | t<A ω}) :=
    Antitone.measurable (fun _ _ h => measure_mono (fun _ hk => lt_of_le_of_lt h hk))
  have lim := log_kernel_limit T m.ennreal_toReal (fun _ => ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩) hlim
  have tip : Tendsto (fun u : ℝ => -log u) (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  norm_num [Nat.factorial]
  apply (lim.comp tip).congr'
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with u hu hu1
  have hw : 0 < -log u := neg_pos.mpr (log_neg hu hu1)
  rw [tail_layercake μ hA hpos hu]
  change (∫ v : ℝ, scaleKernel T (-log u) v) = _
  rw [← log_change T hw,neg_neg,exp_log hu,mul_neg]


/-- A tail of order ten gives the absolute moments of every coefficient up
to degree nine. No exponential moment is assumed. -/
theorem moments_of_tenth_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hpos : ∀ ω, 0≤A ω)
    {D : ℝ} (hlim : Tendsto (fun t : ℝ => t^10 * μ.real {ω | t<A ω}) atTop (𝓝 D))
    (k : ℕ) (hk : k≤9) : Integrable (fun ω => A ω^k) μ := by
  let T (t : ℝ) := μ.real {ω | t<A ω}
  have mt : Measurable (fun t : ℝ => μ {ω | t<A ω}) :=
    Antitone.measurable (fun _ _ h => measure_mono (fun _ hk => lt_of_le_of_lt h hk))
  have mT : Measurable T := mt.ennreal_toReal
  obtain ⟨B, _, bound⟩ := scaled_tail_bound T (fun _ => measureReal_le_one) hlim
  let F (t : ℝ) := t^8*T t
  have mF : Measurable F := (measurable_id.pow_const _).mul mT
  have soft : IntegrableOn F (Ioc 0 1) := by
    refine (integrableOn_const (μ := (volume : Measure ℝ)) (C := (1:ℝ))
      (s := Ioc (0:ℝ) 1) (by simp)).mono' mF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have nn : 0 ≤ T t := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤F t from mul_nonneg (by positivity) nn)]
    exact (mul_le_one₀ (pow_le_one₀ ht.1.le ht.2) nn measureReal_le_one)
  have hard0 : IntegrableOn (fun t : ℝ => B*t^(-2:ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) zero_lt_one).const_mul _
  have hard : IntegrableOn F (Ioi 1) := by
    refine hard0.mono' mF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ)<t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0≤F t from mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
    change t^8*T t ≤ _
    rw [Real.rpow_neg ht0.le, Real.rpow_two,←div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos ht0)).mpr
    simpa only [show t^8*T t*t^2=t^10*T t by ring] using bound t ht0.le
  have hF : IntegrableOn F (Ioi 0) := (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)) ▸
    (integrableOn_union.mpr ⟨soft,hard⟩)
  have eq := lintegral_comp_eq_lintegral_meas_lt_mul (f := A) (g := fun t : ℝ => t^8) μ
    (Eventually.of_forall hpos) hA.aemeasurable (fun t _ => (continuous_id.pow 8).intervalIntegrable ..)
    (Eventually.of_forall (fun t => by positivity))
  have f9 : Integrable (fun ω => A ω^9/9) μ := by
    refine ⟨(by fun_prop : Measurable (fun ω => A ω^9/9)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun ω : Ω => div_nonneg (pow_nonneg (hpos ω) 9) (by norm_num : (0:ℝ)≤9)))).mpr ?_⟩
    have q (ω : Ω) : (∫ t in (0:ℝ)..A ω, t^8) = A ω^9/9 := by rw [integral_pow]; norm_num
    simp_rw [q] at eq
    rw [eq]
    have nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] F := Eventually.of_forall fun t =>
      mul_nonneg (by positivity) ENNReal.toReal_nonneg
    apply lt_of_eq_of_lt _ ((hasFiniteIntegral_iff_ofReal nn).mp hF.hasFiniteIntegral)
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only [F,T]
    rw [ENNReal.ofReal_mul (by positivity)]
    simp [measureReal_def,mul_comm]
  have hi : Integrable (fun ω => 1+9*(A ω^9/9)) μ := (integrable_const 1).add (f9.const_mul 9)
  refine hi.mono' (hA.pow_const _).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hpos ω) k)]
  by_cases h : A ω≤1
  · have := pow_le_one₀ (hpos ω) h (n := k)
    linarith [pow_nonneg (hpos ω) 9]
  · have := pow_le_pow_right₀ (le_of_not_ge h) hk
    linarith

/-- The subtracted polynomial in the neutral-tip theorem is formed from the
moments of the same observable as the Laplace transform. -/
def chargeMomentPolynomial {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ) (u : ℝ) :=
  ∑ k ∈ Finset.range 10, ((-u)^k/(k.factorial:ℝ)) * ∫ ω, A ω^k ∂μ

theorem charge_log_coefficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hpos : ∀ ω, 0≤A ω)
    {D : ℝ} (hlim : Tendsto (fun t : ℝ => t^10 * μ.real {ω | t<A ω}) atTop (𝓝 D)) :
    Tendsto (fun u : ℝ => ((∫ ω, exp (-(u*A ω)) ∂μ) - chargeMomentPolynomial μ A u) /
      (u^10*log (1/u))) (𝓝[>] 0) (𝓝 (D/(Nat.factorial 9:ℝ))) := by
  apply (laplace_log_remainder μ hA hpos hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hei : Integrable (fun ω => exp (-(u*A ω))) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le (hpos ω)))
  have hi (k : ℕ) (hk : k ∈ Finset.range 10) :=
    (moments_of_tenth_tail μ hA hpos hlim k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk))).const_mul
      ((-u)^k/(k.factorial:ℝ))
  have ep (ω : Ω) : laplacePoly 9 (u*A ω) =
      ∑ k ∈ Finset.range 10, ((-u)^k/(k.factorial:ℝ))*A ω^k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [←neg_mul,mul_pow]
    ring
  simp_rw [ep]
  rw [integral_sub hei (integrable_finset_sum _ hi),integral_finset_sum _ hi]
  simp only [integral_const_mul,chargeMomentPolynomial]


private def weightedMark (a : ℝ) (k : ℕ) (u : ℝ) := (-a)^k*exp (-(u*a))

private theorem weightedMark_derivative (a u : ℝ) (k : ℕ) :
    HasDerivAt (weightedMark a k) (weightedMark a (k+1) u) u := by
  apply (((((hasDerivAt_id u).mul_const a).neg.exp).const_mul ((-a)^k))).congr_deriv
  dsimp [weightedMark]
  rw [pow_succ]
  ring

private theorem weightedMark_bound {a u : ℝ} (ha : 0≤a) (hu : 0≤u) (k : ℕ) :
    ‖weightedMark a k u‖ ≤ a^k := by
  dsimp [weightedMark]
  rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg ha,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (pow_nonneg ha _) (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu ha)))

private theorem weighted_laplace_derivative {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A : Ω → ℝ} (hA : Measurable A) (hpos : ∀ ω, 0≤A ω) (k : ℕ)
    (hi : Integrable (fun ω => A ω^k) μ) (hi' : Integrable (fun ω => A ω^(k+1)) μ)
    {u : ℝ} (hu : 0≤u) :
    HasDerivWithinAt (fun t => ∫ ω, weightedMark (A ω) k t ∂μ)
      (∫ ω, weightedMark (A ω) (k+1) u ∂μ) (Ici 0) u := by
  have meas (j : ℕ) (v : ℝ) : Measurable (fun ω => weightedMark (A ω) j v) := by
    unfold weightedMark
    fun_prop
  have inp (v : ℝ) (hv : 0≤v) : Integrable (fun ω => weightedMark (A ω) k v) μ :=
    hi.mono' (meas _ _).aestronglyMeasurable (Eventually.of_forall fun ω => weightedMark_bound (hpos ω) hv k)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs := @self_mem_nhdsWithin _ _ u (Ici (0:ℝ) \ {u})
  have dct : Tendsto (fun v => ∫ ω, slope (weightedMark (A ω) k) u v ∂μ)
      (𝓝[Ici 0 \ {u}] u) (𝓝 (∫ ω, weightedMark (A ω) (k+1) u ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => A ω^(k+1))
    · apply Eventually.of_forall
      intro v
      simp only [slope_def_field]
      exact (((meas _ _).sub (meas _ _)).div_const _).aestronglyMeasurable
    · filter_upwards [hs] with v hv
      refine Eventually.of_forall fun ω => ?_
      let a := A ω
      have lip := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (weightedMark_derivative a t k).hasDerivWithinAt)
        (fun t ht => weightedMark_bound (hpos ω) ht (k+1)) hu hv.1
      have hn : v≠u := hv.2
      rw [slope_def_field,norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).mpr lip
    · exact hi'
    · exact Eventually.of_forall fun ω =>
        hasDerivWithinAt_iff_tendsto_slope.mp (weightedMark_derivative (A ω) u k).hasDerivWithinAt
  apply dct.congr'
  filter_upwards [hs] with v hv
  simp only [slope_def_field,integral_div,integral_sub (inp _ hv.1) (inp _ hu)]

/-- Finite absolute moments through any finite order give the corresponding
right derivatives in squared charge at zero. -/
theorem laplace_charge_jet_of_finite_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A : Ω → ℝ} (hA : Measurable A) (hpos : ∀ ω, 0≤A ω)
    {N : ℕ} (moments : ∀ n : ℕ, n≤N → Integrable (fun ω => A ω^n) μ)
    (k : ℕ) (hk : k≤N) :
    iteratedDerivWithin k (fun u : ℝ => ∫ ω, exp (-(u*A ω)) ∂μ) (Ici 0) 0 =
      (-1:ℝ)^k * ∫ ω, A ω^k ∂μ := by
  have eq (j : ℕ) (hj : j≤N) : ∀ u ∈ Ici (0:ℝ),
      iteratedDerivWithin j (fun t : ℝ => ∫ ω, exp (-(t*A ω)) ∂μ) (Ici 0) u =
        (∫ ω, weightedMark (A ω) j u ∂μ) := by
    induction j with
    | zero => intro u _; simp [weightedMark]
    | succ j ih =>
      intro u hu
      rw [iteratedDerivWithin_succ]
      have prior := ih (by omega)
      rw [derivWithin_congr prior (prior u hu)]
      exact (weighted_laplace_derivative μ hA hpos j (moments _ (by omega))
        (moments _ hj) hu).derivWithin (uniqueDiffOn_Ici _ u hu)
  rw [eq k hk 0 Set.left_mem_Ici,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only [weightedMark]
  rw [zero_mul,neg_zero,exp_zero,mul_one,neg_pow]

/-- All coefficients through order nine are the true derivatives from the
physical (nonnegative) squared-charge side, including the endpoint u=0. -/
theorem laplace_charge_jet_of_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A : Ω → ℝ} (hA : Measurable A) (hpos : ∀ ω, 0≤A ω)
    (moments : ∀ n : ℕ, n≤9 → Integrable (fun ω => A ω^n) μ)
    (k : ℕ) (hk : k≤9) :
    iteratedDerivWithin k (fun u : ℝ => ∫ ω, exp (-(u*A ω)) ∂μ) (Ici 0) 0 =
      (-1:ℝ)^k * ∫ ω, A ω^k ∂μ :=
  laplace_charge_jet_of_finite_moments μ hA hpos moments k hk


theorem laplace_charge_jet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hpos : ∀ ω, 0≤A ω)
    {D : ℝ} (hlim : Tendsto (fun t : ℝ => t^10*μ.real {ω | t<A ω}) atTop (𝓝 D))
    (k : ℕ) (hk : k≤9) :
    iteratedDerivWithin k (fun u : ℝ => ∫ ω, exp (-(u*A ω)) ∂μ) (Ici 0) 0 =
      (-1:ℝ)^k * ∫ ω, A ω^k ∂μ :=
  laplace_charge_jet_of_moments μ hA hpos (moments_of_tenth_tail μ hA hpos hlim) k hk

/-- For a strictly positive tail coefficient the residual after the even
electric orders through eighteen has infinite positive coefficient at
order twenty. The substitution here is the physical squared charge u=e². -/
theorem positive_tail_twentieth_order {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hpos : ∀ ω, 0≤A ω)
    {D : ℝ} (hD : 0<D) (hlim : Tendsto (fun t : ℝ => t^10 * μ.real {ω | t<A ω}) atTop (𝓝 D)) :
    Tendsto (fun e : ℝ => ((∫ ω, exp (-(e^2*A ω)) ∂μ) - chargeMomentPolynomial μ A (e^2)) / e^20)
      (𝓝[>] 0) atTop := by
  have logtop : Tendsto (fun u : ℝ => log (1/u)) (𝓝[>] 0) atTop := by
    simpa only [one_div,log_inv] using (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  have grow := (charge_log_coefficient μ hA hpos hlim).pos_mul_atTop
    (div_pos hD (by positivity)) logtop
  have esq : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with e he using (show 0 < (e:ℝ)^2 from sq_pos_of_pos (mem_Ioi.mp he))
  apply (grow.comp esq).congr'
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))] with e he h1
  have el : 0<e := he
  have ee : e^2<1 := pow_lt_one₀ el.le h1 (by decide)
  have logne : log (1/e^2) ≠ 0 := (log_pos ((one_lt_div (sq_pos_of_pos el)).mpr ee)).ne'
  dsimp only [Function.comp_apply]
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ logne,←pow_mul]


/-- The quartic radial marginal, with the physical radial cutoff included in
ρ. For the neutral preparation ρ is the squared ground function on (0,1]. -/
def quarticRadiusLaw (ρ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun r => ENNReal.ofReal (r^4*ρ r))

theorem normalized_quartic_radius {ρ : ℝ → ℝ} (hn : ∀ r : ℝ, 0<r → 0≤ρ r)
    (hi : IntegrableOn (fun r : ℝ => r^4*ρ r) (Ioi 0))
    (hnorm : (∫ r in Ioi (0:ℝ), r^4*ρ r) = 1) : IsProbabilityMeasure (quarticRadiusLaw ρ) := by
  constructor
  rw [quarticRadiusLaw,withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi,hnorm,ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  exact mul_nonneg (by positivity) (hn r hr)

theorem quartic_product_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hn : ∀ r : ℝ, 0<r → 0≤ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] (A : ℝ → Ω → ℝ) (hA : Measurable (Function.uncurry A))
    (t : ℝ) : ((quarticRadiusLaw ρ).prod μ).real {p | t<A p.1 p.2} =
      ∫ r in Ioi 0, r^4*ρ r*μ.real {ω | t<A r ω} := by
  let ν := quarticRadiusLaw ρ
  let S : Set (ℝ × Ω) := {p | t < A p.1 p.2}
  have ms : MeasurableSet S := measurableSet_lt measurable_const hA
  have ind : Integrable (S.indicator (1 : (ℝ × Ω) → ℝ)) (ν.prod μ) :=
    (integrable_const 1).indicator ms
  change (ν.prod μ).real S = _
  rw [←integral_indicator_one ms,integral_prod _ ind]
  have eq (r : ℝ) : (∫ ω, S.indicator 1 (r,ω) ∂μ) = μ.real {ω | t<A r ω} := by
    have ma : Measurable (A r) := by
      change Measurable ((Function.uncurry A) ∘ Prod.mk r)
      exact hA.comp (measurable_prodMk_left (x := r))
    exact integral_indicator_one (measurableSet_lt measurable_const ma)
  simp_rw [eq]
  dsimp [ν,quarticRadiusLaw]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hn r hr))]

/-- The normalized joint radial/heat-step observable, with an optional
correlated nonnegative Coulomb increment. Its right Taylor coefficient is
obtained from local chord scaling and moment bounds under this very same law.
Setting H=0 gives the instantaneous observable. -/
theorem quartic_charge_log_coefficient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0≤Y ω)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hn : ∀ r, 0<r → 0≤ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {ρ₀ B C : ℝ} (hB : 0≤B)
    (hrBound : ∀ r, 0<r → |ρ r|≤B) (hrTip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (A : ℝ → Ω → ℝ) (hA : Measurable (Function.uncurry A)) (hA0 : ∀ r ω, 0≤A r ω)
    (hloc : ∀ᵐ ω ∂μ, Tendsto (fun r => sqrt r*A r ω) (𝓝[>] 0) (𝓝 (Y ω/(16*π))))
    (h12 : ∀ r, 0<r → Integrable (fun ω => (sqrt r*A r ω)^12) μ ∧
      (∫ ω, (sqrt r*A r ω)^12 ∂μ) ≤ C)
    (H : ℝ × Ω → ℝ) (hH : Measurable H) (hH0 : ∀ p, 0≤H p)
    {q : ℝ} (hq : 10<q) (hHi : Integrable (fun p => H p^q) ((quarticRadiusLaw ρ).prod μ)) :
    let ξ := (quarticRadiusLaw ρ).prod μ
    let J (p : ℝ × Ω) := A p.1 p.2+H p
    Tendsto (fun u : ℝ => ((∫ p, exp (-(u*J p)) ∂ξ) - chargeMomentPolynomial ξ J u)/(u^10*log (1/u)))
      (𝓝[>] 0) (𝓝 ((ρ₀*(∫ ω, Y ω^10 ∂μ)/(5*(16*π)^10))/(Nat.factorial 9:ℝ))) := by
  intro ξ J
  have cov := one_hop_radial_tail μ hY hY0 hρ hB hrBound hrTip A hA
    (fun r _ => hA0 r) hloc h12
  have joint := cov.congr (fun t => congrArg (t^10*·) (quartic_product_tail μ hρ hn A hA t).symm)
  exact charge_log_coefficient ξ (hA.add hH) (fun p => add_nonneg (hA0 p.1 p.2) (hH0 p))
    (tenth_tail_add_coulomb ξ (Function.uncurry A) H hH0 hq hHi joint)


/-- Specialization to the manuscript's three-dimensional heat step. A is half
of the transverse variance on a heat-scaled lifted chord, extended by zero
above the physical radial interval. The two printed global bounds imply
uniform twelfth-moment control, and the logarithmic local image/projection
estimate implies its exact tip coefficient. -/
theorem heat_chord_charge_coefficient {κ c C : ℝ} (hk : 0<κ) (hc : 0<c) (hC : 0≤C)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hn : ∀ r, 0<r → 0≤ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {ρ₀ B : ℝ} (hB : 0≤B)
    (hrBound : ∀ r, 0<r → |ρ r|≤B) (hrTip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (A : ℝ → HeatStepSpace → ℝ) (ma : Measurable (Function.uncurry A)) (hA0 : ∀ r y, 0≤A r y)
    (hExt : ∀ r, 1<r → ∀ y, A r y=0)
    (short : ∀ r y, 0<r → r≤1 → sqrt r*‖y‖≤c →
      A r y ≤ C*((sqrt r*‖y‖)^2 + (sqrt r*‖y‖)/r))
    (long : ∀ r y, 0<r → r≤1 → c<sqrt r*‖y‖ →
      A r y ≤ C*(1+r⁻¹^2)*(sqrt r*‖y‖)^2)
    (herr : ∀ y : HeatStepSpace, ∃ K : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ),
      |A r y - scalarHalfVariance r (sqrt r*‖y‖)| ≤ K*(1+|log r|))
    (H : ℝ × HeatStepSpace → ℝ) (hH : Measurable H) (hH0 : ∀ p, 0≤H p)
    {q : ℝ} (hq : 10<q) (hHi : Integrable (fun p => H p^q) ((quarticRadiusLaw ρ).prod (heatStepLaw κ))) :
    let ξ := (quarticRadiusLaw ρ).prod (heatStepLaw κ)
    let J (p : ℝ × HeatStepSpace) := A p.1 p.2+H p
    Tendsto (fun u : ℝ => ((∫ p, exp (-(u*J p)) ∂ξ)-chargeMomentPolynomial ξ J u)/(u^10*log (1/u)))
      (𝓝[>] 0) (𝓝 ((ρ₀*(10395*(2*κ)^5)/(5*(16*π)^10))/(Nat.factorial 9:ℝ))) := by
  haveI := heat_step_probability hk
  intro ξ J
  obtain ⟨K,hmom⟩ := chord_twelfth_heat_moment hk hc hC A ma hA0 short long
  have hK : 0≤K := (integral_nonneg (fun y => by positivity : ∀ y : HeatStepSpace,
    0≤(sqrt (1:ℝ)*A 1 y)^12) (μ := heatStepLaw κ)).trans (hmom 1 zero_lt_one le_rfl).2
  have hmom' (r : ℝ) (hr : 0<r) : Integrable (fun y => (sqrt r*A r y)^12) (heatStepLaw κ) ∧
      (∫ y, (sqrt r*A r y)^12 ∂heatStepLaw κ) ≤ K := by
    by_cases h : r≤1
    · exact hmom r hr h
    · simp [hExt r (lt_of_not_ge h),hK]
  have lim := quartic_charge_log_coefficient (heatStepLaw κ) continuous_norm.measurable norm_nonneg
    hρ hn hB hrBound hrTip A ma hA0 (Eventually.of_forall fun y => by
      obtain ⟨k,hy⟩ := herr y
      exact chord_tip_with_log_error (norm_nonneg y) (fun r => A r y) k hy) hmom' H hH hH0 hq hHi
  simpa only [heat_step_expected_tenth hk] using lim
end UV.NeutralTipCharge
