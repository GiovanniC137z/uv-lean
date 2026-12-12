import UV.RevisionGaussExchange

/-! The instantaneous-rate prescription. The estimate uses the
momentum flow on the unit interval and the entry second moment. -/
noncomputable section
open Real MeasureTheory Set
namespace UV.Recoil

def rate (u σ p : ℝ) := u*(u+√(u^2+σ+p^2))

private theorem compare_flow {f d : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (d x) x)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ d x) : MonotoneOn f (Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(h x (interior_subset hx)).deriv]; exact hp x (interior_subset hx))

private theorem growth {u σ : ℝ} (hu : 0<u) (hs : 0≤σ)
    {p : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt p (rate u σ (p x)) x)
    : MonotoneOn (fun x => p x - 2*u^2*x) (Icc 0 1) ∧ exp (u/2) * p (1/2) ≤ p 1 := by
  have step (v : ℝ) : 2*u^2 ≤ rate u σ v ∧ u*v ≤ rate u σ v := by
    have z := sq_sqrt (by positivity : 0 ≤ u^2+σ+v^2)
    have n := sqrt_nonneg (u^2+σ+v^2)
    unfold rate
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (show u ≤ √(u^2+σ+v^2) by nlinarith) hu.le]
    · exact mul_le_mul_of_nonneg_left (by nlinarith) hu.le
  have m : MonotoneOn (fun x => p x - 2*u^2*x) (Icc 0 1) :=
    compare_flow (fun x hx => (h x hx).sub ((hasDerivAt_id x).const_mul (2*u^2)))
      (fun x _ => by simpa using sub_nonneg.mpr (step (p x)).1)
  have n : MonotoneOn (fun x => exp (u*(1-x))*p x) (Icc 0 1) := by
    apply compare_flow (fun x hx => ((((hasDerivAt_id x).const_sub 1).const_mul u).exp).mul (h x hx))
    intro x _
    simp only [id_eq]
    nlinarith only [mul_le_mul_of_nonneg_left (step (p x)).2 (exp_pos (u*(1-x))).le]
  have hn := n (show (1:ℝ)/2 ∈ Icc 0 1 by norm_num) (show 1 ∈ Icc (0:ℝ) 1 by norm_num)
    (by norm_num)
  simp only [sub_self,mul_zero,exp_zero,one_mul,show u*(1-1/2)=u/2 by ring] at hn
  exact ⟨m,hn⟩

theorem transit {u σ : ℝ} (hu : 0<u) (hs : 0≤σ)
    {p : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt p (rate u σ (p x)) x)
    (hi : |p 0| ≤ u^2/2) :
    u^2/2 ≤ p (1/2) ∧ u^2*exp (u/2)/2 ≤ p 1 := by
  obtain ⟨m,hn⟩ := growth hu hs h
  have a : u^2/2 ≤ p (1/2) := by
    have hm := m (show 0 ∈ Icc (0:ℝ) 1 by norm_num) (show (1:ℝ)/2 ∈ Icc 0 1 by norm_num)
      (by norm_num)
    dsimp only at hm
    linarith [neg_le_abs (p 0)]
  exact ⟨a,by nlinarith only [hn,mul_le_mul_of_nonneg_left a (exp_pos (u/2)).le]⟩

def cost (r s L p : ℝ) := 1/(r+√(r^2+s+p^2/L^2))

theorem integrated {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r s L u σ I : ℝ} (hr : 0<r) (hs : 0≤s) (hL : 0<L) (hu : 0<u) (hσ : 0≤σ)
    (hi : Integrable (fun p => p^2) μ) (hv : (∫ p, p^2 ∂μ) = I/4)
    (P : ℝ → ℝ → ℝ) (hP : Measurable fun x => P x 1)
    (start : ∀ᵐ x ∂μ, P x 0 = x)
    (flow : ∀ᵐ x ∂μ, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (P x) (rate u σ (P x t)) t) :
    Integrable (fun x => cost r s L (P x 1)) μ ∧
    (∫ x, cost r s L (P x 1) ∂μ) ≤ 2*L/u^2*exp (-u/2)+I/(r*u^4) := by
  have upper (p) : cost r s L p ≤ 1/r :=
    one_div_le_one_div_of_le hr (le_add_of_nonneg_right (sqrt_nonneg _))
  have hc : Integrable (fun x => cost r s L (P x 1)) μ := by
    apply Integrable.mono' (integrable_const (1/r))
    · apply Measurable.aestronglyMeasurable; unfold cost; fun_prop
    filter_upwards with x
    rw [Real.norm_of_nonneg (by unfold cost; positivity : 0 ≤ cost r s L (P x 1))]
    exact upper _
  let c := 2*L/u^2*exp (-u/2)
  have hc' : 0<c := by unfold c; positivity
  have h : (∫ x, cost r s L (P x 1) ∂μ) ≤ ∫ x, c+4*x^2/(r*u^4) ∂μ := by
    apply integral_mono_ae hc ((integrable_const _).add ((hi.const_mul 4).div_const _))
    filter_upwards [start,flow] with x hx hf
    by_cases h : |x| ≤ u^2/2
    · have he := (transit hu hσ hf (by rwa [hx])).2
      let w := √(r^2+s+(P x 1)^2/L^2)
      have hp : P x 1/L ≤ w := by
        apply le_sqrt_of_sq_le
        rw [div_pow]
        nlinarith
      have hz : 0<w := by unfold w; positivity
      apply le_add_of_le_of_nonneg _ (by positivity)
      change 1/(r+w) ≤ 2*L/u^2*exp (-u/2)
      rw [neg_div,exp_neg,←div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(div_le_iff₀ hL).1 hp]
    · apply (upper _).trans
      apply le_add_of_nonneg_of_le hc'.le
      rw [div_le_div_iff₀ hr (by positivity)]
      have ht : u^4 ≤ 4*x^2 := by nlinarith [sq_abs x,abs_nonneg x]
      nlinarith [mul_le_mul_of_nonneg_left ht hr.le]
  rw [integral_add (integrable_const _) ((hi.const_mul 4).div_const _),integral_const,
    show μ.real univ = 1 by simp,one_smul,integral_div,integral_const_mul,hv] at h
  exact ⟨hc,h.trans_eq (by unfold c; ring)⟩

theorem quarter_transit {u σ : ℝ} (hu : 0<u) (hs : 0≤σ)
    {p : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt p (rate u σ (p x)) x)
    (hi : -(u^2*exp (u/4)/4) ≤ p 0) :
    u^2/4 ≤ p (1/2) ∧ u^2*exp (u/2)/4 ≤ p 1 := by
  obtain ⟨m,hn⟩ := growth hu hs h
  have back : MonotoneOn (fun x => exp (u*x)*p x) (Icc 0 1) := by
    apply compare_flow (fun x hx => (((hasDerivAt_id x).const_mul u).exp).mul (h x hx))
    intro x _
    have hz : -p x ≤ √(u^2+σ+p x^2) := le_sqrt_of_sq_le (by nlinarith)
    have he : u*(-p x) ≤ rate u σ (p x) :=
      mul_le_mul_of_nonneg_left (by linarith) hu.le
    simp only [id_eq]
    nlinarith only [mul_le_mul_of_nonneg_left he (exp_pos (u*x)).le]
  have hb := back (show 0 ∈ Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)/4 ∈ Icc 0 1 by norm_num) (by norm_num)
  simp only [mul_zero,exp_zero,one_mul,show u*(1/4)=u/4 by ring] at hb
  have quarter : -(u^2/4) ≤ p (1/4) := by
    apply le_of_mul_le_mul_left _ (exp_pos (u/4))
    linarith
  have a : u^2/4 ≤ p (1/2) := by
    have hm := m (show (1:ℝ)/4 ∈ Icc 0 1 by norm_num) (show (1:ℝ)/2 ∈ Icc 0 1 by norm_num)
      (by norm_num)
    dsimp only at hm
    linarith
  exact ⟨a,by nlinarith only [hn,mul_le_mul_of_nonneg_left a (exp_pos (u/2)).le]⟩


/-- Inverse oscillator energy under the momentum law pushed through
a unit transit. A and B are the input cutoff and output floor. -/
theorem oscillator_cutoff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L I A B : ℝ} (hL : 0<L) (hA : 0<A) (hB : 0<B)
    (hi : Integrable (fun p => p^2) μ) (hv : (∫ p, p^2 ∂μ) = I/4)
    {F : ℝ → ℝ} (hm : Measurable F) (good : ∀ᵐ x ∂μ, |x| ≤ A → B ≤ F x) :
    (∫ p, L/√(1+p^2) ∂μ.map F) ≤ L ∧
    (∫ p, L/√(1+p^2) ∂μ.map F) ≤ L/B + L*(I/4)/A^2 := by
  have le (x : ℝ) : L/√(1+x^2) ≤ L :=
    div_le_self hL.le (le_sqrt_of_sq_le (by nlinarith))
  rw [integral_map hm.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
  have hf : Integrable (fun x => L/√(1+F x^2)) μ := by
    apply Integrable.mono' (integrable_const L) (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact le _
  refine ⟨by simpa using integral_mono hf (integrable_const L) (fun x => le (F x)),?_⟩
  have h : (∫ x, L/√(1+F x^2) ∂μ) ≤ ∫ x, L/B+L*x^2/A^2 ∂μ := by
    apply integral_mono_ae hf ((integrable_const _).add ((hi.const_mul L).div_const _))
    filter_upwards [good] with x hx
    by_cases ha : |x| ≤ A
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact div_le_div_of_nonneg_left hL.le hB ((hx ha).trans (le_sqrt_of_sq_le (by linarith)))
    · apply (le _).trans
      apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs x]) hL.le
  rw [integral_add (integrable_const _) ((hi.const_mul L).div_const _),integral_const,
    show μ.real univ = 1 by simp,one_smul,integral_div,integral_const_mul,hv] at h
  exact h



theorem oscillator {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L u σ I : ℝ} (hL : 0<L) (hu : 0<u) (hσ : 0≤σ)
    (hi : Integrable (fun p => p^2) μ) (hv : (∫ p, p^2 ∂μ) = I/4)
    (P : ℝ → ℝ → ℝ) (hP : Measurable fun x => P x 1)
    (start : ∀ᵐ x ∂μ, P x 0 = x)
    (flow : ∀ᵐ x ∂μ, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (P x) (rate u σ (P x t)) t) :
    let b := ∫ p, L/√(1+p^2) ∂μ.map (fun x => P x 1)
    b ≤ L ∧ b ≤ 2*L*exp (-u/2)/u^2+L*I/u^4 ∧
    b ≤ 4*L*exp (-u/2)*((u^2)⁻¹+I*(u^4)⁻¹) := by
  intro b
  have low := oscillator_cutoff hL (by positivity : 0<u^2/2)
    (by positivity : 0<u^2*exp (u/2)/2) hi hv hP (by
      filter_upwards [start,flow] with x hx hf ha
      exact (transit hu hσ hf (by rwa [hx])).2)
  have high := oscillator_cutoff hL (by positivity : 0<u^2*exp (u/4)/4)
    (by positivity : 0<u^2*exp (u/2)/4) hi hv hP (by
      filter_upwards [start,flow] with x hx hf ha
      exact (quarter_transit hu hσ hf (by rw [hx];exact (abs_le.mp ha).1)).2)
  refine ⟨low.1,low.2.trans_eq ?_,high.2.trans_eq ?_⟩
  · rw [neg_div,exp_neg]
    field_simp
    ring
  · rw [neg_div,exp_neg,show exp (u/2) = exp (u/4)^2 by
      rw [sq,←exp_add];congr 1;ring]
    field_simp

end UV.Recoil
