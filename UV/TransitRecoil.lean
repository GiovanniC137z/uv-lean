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

theorem transit {u σ : ℝ} (hu : 0<u) (hs : 0≤σ)
    {p : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt p (rate u σ (p x)) x)
    (hi : |p 0| ≤ u^2/2) :
    u^2/2 ≤ p (1/2) ∧ u^2*exp (u/2)/2 ≤ p 1 := by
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
  have a : u^2/2 ≤ p (1/2) := by
    have hm := m (show 0 ∈ Icc (0:ℝ) 1 by norm_num) (show (1:ℝ)/2 ∈ Icc 0 1 by norm_num)
      (by norm_num)
    dsimp only at hm
    linarith [neg_le_abs (p 0)]
  have n : MonotoneOn (fun x => exp (u*(1-x))*p x) (Icc 0 1) := by
    apply compare_flow (fun x hx => ((((hasDerivAt_id x).const_sub 1).const_mul u).exp).mul (h x hx))
    intro x _
    simp only [id_eq]
    nlinarith only [mul_le_mul_of_nonneg_left (step (p x)).2 (exp_pos (u*(1-x))).le]
  have hn := n (show (1:ℝ)/2 ∈ Icc 0 1 by norm_num) (show 1 ∈ Icc (0:ℝ) 1 by norm_num)
    (by norm_num)
  simp only [sub_self,mul_zero,exp_zero,one_mul,show u*(1-1/2)=u/2 by ring] at hn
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

end UV.Recoil
