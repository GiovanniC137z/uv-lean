import UV.ContinuationSewingLog
/-! The two-polarization test uses the reciprocal dispersion kernel,
without the extra spectral numerator of the transverse Hessian. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Filter UV.ContinuationSewing UV.RevisionSpectrum
open scoped ENNReal
open private UV.ContinuationSewing.int_abs_mono UV.ContinuationSewing.trunc_mul_abs_bound
  from UV.ContinuationSewingLog

def dispersion (ρ : Measure ℝ) (P : Polynomial ℝ) (g : ℝ → Polynomial ℝ) (sign x : ℝ) :=
  sign*(P.eval x+∫ s,(s+x)⁻¹-(g s).eval x ∂ρ)
def forwardKernel (n : ℕ) (x s : ℝ) :=
  (n.factorial*x^n)/(∏ j ∈ Finset.range (n+1), (s+x+(j:ℝ)*x))

variable (ρ : Measure ℝ) (P : Polynomial ℝ) (g : ℝ → Polynomial ℝ)
    {sign : ℝ} (sg : |sign|=1) (n : ℕ)
    {R : ℝ} (hr : 0<R) (hp : P.natDegree<n)
    (hs : ∀ᵐ s ∂ρ, 0≤s) (hg : ∀ᵐ s ∂ρ, (g s).natDegree<n)
    (hf : ∀ x≥R, Integrable (fun s => (s+x)⁻¹-(g s).eval x) ρ)

include sg hr hp hs hg hf in
theorem dispersion_difference {x : ℝ} (hx : R≤x) :
    Integrable (forwardKernel n x) ρ ∧
    |reciprocalDiff x n (dispersion ρ P g sign) x| =
      ∫ s,forwardKernel n x s ∂ρ := by
  have h := hr.trans_le hx
  obtain ⟨hi,eq⟩ := reciprocalDiff_integral ρ
    (fun y s => (s+y)⁻¹-(g s).eval y) h.le hf n x hx
  have e : (fun s => reciprocalDiff x n (fun y => (s+y)⁻¹-(g s).eval y) x)
      =ᵐ[ρ] forwardKernel n x := by
    filter_upwards [hs,hg] with s h0 h1
    rw [show (fun y => (s+y)⁻¹-(g s).eval y) =
        (fun y => (s+y)⁻¹+(-1)*(g s).eval y) by funext;ring,
      reciprocalDiff_add,reciprocalDiff_mul,reciprocalDiff_polynomial _ _ _ h1,
      mul_zero,add_zero,reciprocalDiff_inv s x x (by linarith) h.le]
    rfl
  refine ⟨hi.congr e,?_⟩
  unfold dispersion
  rw [reciprocalDiff_mul,reciprocalDiff_add,reciprocalDiff_polynomial _ _ _ hp,
    zero_add,eq,integral_congr_ae e,abs_mul,sg,one_mul,abs_of_nonneg]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with s h0
  unfold forwardKernel
  positivity

include sg hr hp hs hg hf in
theorem dispersion_scaled {x : ℝ} (hx : R≤x) :
    x*|reciprocalDiff x n (dispersion ρ P g sign) x| =
      ∫ s,(n.factorial*x^(n+1))/(∏ j ∈ Finset.range (n+1), (s+((j:ℝ)+1)*x)) ∂ρ := by
  rw [(dispersion_difference ρ P g sg n hr hp hs hg hf hx).2,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  have e (j : ℕ) : s+((j:ℝ)+1)*x=s+x+(j:ℝ)*x := by ring
  simp_rw [e]
  unfold forwardKernel;ring

include hr hs in
theorem reciprocal_band {a b : ℝ} (ha : 0<a) (hb : a≤b) (hbr : b≤R)
    (fin : ρ (Icc a b)≠⊤) {x : ℝ} (hx : R≤x)
    (hi : Integrable (forwardKernel (n+1) x) ρ) :
    (bandConstant n a/b*ρ.real (Icc a b))/x ≤ ∫ s,forwardKernel (n+1) x s ∂ρ := by
  have hh := hr.trans_le hx
  have hB := ha.trans_le hb
  let c := bandConstant n a/b/x
  have ii : Integrable ((Icc a b).indicator fun _ => c) ρ :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const fin)
  have ht := integral_mono_ae ii hi (by
    filter_upwards [hs] with s h0
    by_cases h : s∈Icc a b
    · rw [indicator_of_mem h]
      have hl := differenceKernel_band_lower n ha h.1 (h.2.trans (hbr.trans hx))
      have he : differenceKernel n s x x = s*forwardKernel (n+1) x s := by
        unfold differenceKernel forwardKernel;ring
      rw [he] at hl
      unfold c
      rw [div_right_comm, div_le_iff₀ hB, mul_comm (forwardKernel _ _ _)]
      exact hl.trans (mul_le_mul_of_nonneg_right h.2 (by unfold forwardKernel; positivity))
    rw [indicator_of_notMem h]
    unfold forwardKernel;positivity)
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul] at ht
  unfold c at ht
  convert ht using 1
  ring

def shellSum (K : ℝ → ℝ) (x : ℝ) : ℕ → ℝ → ℝ
  | 0,k => |K (k*x)|
  | m+1,k => shellSum K x m k + shellSum K x m (k+1)

def ringCost (F : ℝ → ℝ) (x : ℝ) := x*|F x|^2

private theorem diff_cost (F : ℝ → ℝ) {x : ℝ} (hx : 0<x) (m : ℕ)
    (k : ℝ) (hk : 1≤k) :
    x*(reciprocalDiff x m F (k*x))^2 ≤ 2^m*shellSum (ringCost F) x m k := by
  induction m generalizing k with
  | zero =>
    rw [reciprocalDiff,shellSum,ringCost,sq_abs,pow_zero,one_mul]
    apply le_trans _ (le_abs_self _)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx.le hk) (sq_nonneg _)
  | succ m ih =>
    have h1 := ih k hk
    have h2 := ih (k+1) (by linarith)
    rw [reciprocalDiff,shellSum,pow_succ (2:ℝ) m,←show (k+1)*x=k*x+x by ring]
    nlinarith [mul_nonneg hx.le (sq_nonneg
      (reciprocalDiff x m F (k*x)+reciprocalDiff x m F ((k+1)*x)))]

include hr in
private theorem shell_sum_bound (K : ℝ → ℝ) {B : ℝ} (hb : R≤B) (m : ℕ)
    (k : ℝ) (hk : 1≤k) (hi : IntervalIntegrable K volume R ((k+m)*B)) :
    IntervalIntegrable (fun x => shellSum K x m k) volume R B ∧
    (∫ x in R..B, shellSum K x m k) ≤ 2^m * ∫ x in R..((k+m)*B), |K x| := by
  have hB := hr.trans_le hb
  induction m generalizing k with
  | zero =>
    simp only [Nat.cast_zero,add_zero,pow_zero,one_mul,shellSum] at *
    obtain ⟨i,h⟩ := UV.ContinuationSewing.trunc_mul_abs_bound K hr hb hk hi
    exact ⟨i.abs,h⟩
  | succ m ih =>
    have hleft : R≤(k+m)*B :=
      hb.trans (le_mul_of_one_le_left hB.le (by linarith))
    have hright : (k+m)*B≤(k+(m+1:ℕ))*B :=
      mul_le_mul_of_nonneg_right (by push_cast;linarith) hB.le
    have sm : IntervalIntegrable K volume R ((k+m)*B) := by
      apply hi.mono_set
      rw [uIcc_of_le hleft,uIcc_of_le (hleft.trans hright)]
      exact Icc_subset_Icc_right hright
    obtain ⟨i1,h1⟩ := ih k hk sm
    have sub := UV.ContinuationSewing.int_abs_mono hleft (hleft.trans hright) le_rfl hright hi
    have h2 := h1.trans (mul_le_mul_of_nonneg_left sub (by positivity))
    rw [show k+(m+1:ℕ)=k+1+(m:ℝ) by push_cast;ring] at hi h2 ⊢
    obtain ⟨i3,h3⟩ := ih (k+1) (by linarith) hi
    simp only [shellSum]
    refine ⟨i1.add i3,?_⟩
    rw [intervalIntegral.integral_add i1 i3,pow_succ]
    linarith

include hr in
theorem ring_log (F : ℝ → ℝ) (N : ℕ) {c : ℝ} (hc : 0<c)
    (hl : ∀ x≥R,c/x ≤ |reciprocalDiff x N F x|)
    {B : ℝ} (hb : R≤B)
    (hi : IntervalIntegrable (ringCost F) volume R ((1+N)*B)) :
    c^2/(2^N*2^N)*Real.log (B/R) ≤
      ∫ x in R..((1+N)*B),x*|F x|^2 := by
  have hB := hr.trans_le hb
  obtain ⟨i,h⟩ := shell_sum_bound hr (ringCost F) hb N 1 le_rfl hi
  have h0 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume R B := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    rw [uIcc_of_le hb]
    exact fun x hx => (hr.trans_le hx.1).ne'
  have t : (∫ x in R..B,c^2*x⁻¹) ≤ ∫ x in R..B,2^N*shellSum (ringCost F) x N 1 := by
    apply intervalIntegral.integral_mono_on hb (h0.const_mul _) (i.const_mul _)
    intro x hx
    have hp := hr.trans_le hx.1
    have he := diff_cost F hp N 1 le_rfl
    rw [one_mul] at he
    apply le_trans _ he
    have hsq := pow_le_pow_left₀ (div_nonneg hc.le hp.le) (hl x hx.1) 2
    rw [sq_abs] at hsq
    rw [show c^2*x⁻¹=x*(c/x)^2 by field_simp]
    exact mul_le_mul_of_nonneg_left hsq hp.le
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hr hB,
    intervalIntegral.integral_const_mul] at t
  have he := t.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hR : R≤(1+N)*B := hb.trans (le_mul_of_one_le_left hB.le (by simp))
  have e : (∫ x in R..((1+N)*B),x*|F x|^2) =
      ∫ x in R..((1+N)*B),|ringCost F x| := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hR]
    intro x hx
    exact (abs_of_nonneg (mul_nonneg (hr.le.trans hx.1) (sq_nonneg _))).symm
  rw [e,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

include sg hr hs in
theorem physical_ring (m : ℕ) {a b : ℝ} (ha : 0<a) (hb : a≤b) (hbr : b≤R)
    (fin : ρ (Icc a b)≠⊤) (pos : ρ (Icc a b)≠0)
    (hP : P.natDegree<m+1) (hG : ∀ᵐ s ∂ρ,(g s).natDegree<m+1)
    (hF : ∀ x≥R, Integrable (fun s => (s+x)⁻¹-(g s).eval x) ρ)
    (me : Measurable (dispersion ρ P g sign)) :
    ∃ c>0,∀ B≥R, ENNReal.ofReal (c*Real.log (B/R)) ≤
      ∫⁻ x in Ioc R ((1+(m+1:ℕ))*B),ENNReal.ofReal (x*|dispersion ρ P g sign x|^2) := by
  let d := bandConstant m a/b*ρ.real (Icc a b)
  have hd : 0<d := mul_pos (div_pos (bandConstant_pos ha _) (ha.trans_le hb))
    (ENNReal.toReal_pos pos fin)
  have hl (x : ℝ) (hx : R≤x) :
      d/x≤|reciprocalDiff x (m+1) (dispersion ρ P g sign) x| := by
    obtain ⟨hi,e⟩ := dispersion_difference ρ P g sg (m+1) hr hP hs hG hF hx
    rw [e]
    exact reciprocal_band ρ m hr hs ha hb hbr fin hx hi
  refine ⟨d^2/(2^(m+1)*2^(m+1)),by positivity,?_⟩
  intro B hB
  let F := dispersion ρ P g sign
  let s := Ioc R ((1+(m+1:ℕ))*B)
  have he : R≤(1+(m+1:ℕ))*B :=
    hB.trans (le_mul_of_one_le_left (hr.le.trans hB) (by simp;positivity))
  have hn : 0 ≤ᵐ[volume.restrict s] ringCost F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (hr.le.trans hx.1.le) (sq_nonneg _)
  by_cases hi : IntegrableOn (ringCost F) s
  · have t := ring_log hr F (m+1) hd hl hB
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le he).mpr hi)
    rw [intervalIntegral.integral_of_le he] at t
    exact (ENNReal.ofReal_le_ofReal t).trans_eq (ofReal_integral_eq_lintegral_ofReal hi hn)
  have l : (∫⁻ x in s, ENNReal.ofReal (ringCost F x))=⊤ := by
    by_contra h
    apply hi
    have mm : Measurable F := me
    refine ⟨Measurable.aestronglyMeasurable (by unfold ringCost; fun_prop),?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn]
    exact lt_top_iff_ne_top.mpr h
  exact l.symm ▸ le_top

end UV.LocalLaws
