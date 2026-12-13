import UV.MeasuredFinishDispersion
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace UV.MeasuredFinish
open Real MeasureTheory Set
open scoped RealInnerProductSpace

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {X : ℝ}

def pairEnergy (C X s : ℝ) (p b : E) :=
  C + (X+s)*‖b‖^2 + 2*√s*⟪b,p⟫

def pairMinResponse (X s : ℝ) (p : E) := -(√s/(X+s)) • p

theorem pair_gap (C : ℝ) (p b : E) (hX : 0≤X) {s : ℝ} (hs : 0<s) :
    pairEnergy C X s p b = C - ‖p‖^2*(s/(X+s)) +
      (X+s)*‖b - pairMinResponse X s p‖^2 := by
  rw [pairEnergy,pairMinResponse,neg_smul,sub_neg_eq_add,norm_add_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,sq_sqrt hs.le]
  field_simp
  ring

def reduced (μ : Measure ℝ) (C X : ℝ) (p : E) :=
  μ.real univ*C - ‖p‖^2*(∫ s, s/(X+s) ∂μ)

theorem pair_minimum (hμ : ∀ᵐ s ∂μ, 0<s) (hX : 0≤X) (C : ℝ) (p : E) :
    let e := fun b : ℝ → E => fun s => pairEnergy C X s p (b s)
    let r := fun s => pairMinResponse X s p
    Integrable (e r) μ ∧ (∫ s, e r s ∂μ) = reduced μ C X p ∧
      ∀ b, Integrable (e b) μ → reduced μ C X p ≤ ∫ s, e b s ∂μ := by
  intro e r
  have hg : Integrable (fun s => s/(X+s)) μ := by
    apply (integrable_const 1).mono' ((by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards [hμ] with s hs
    rw [norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hX)
  have eq : e r =ᵐ[μ] fun s => C - ‖p‖^2*(s/(X+s)) := by
    filter_upwards [hμ] with s hs
    simp [e,r,pair_gap C p _ hX hs]
  have hi := (integrable_const C (μ := μ)).sub (hg.const_mul (‖p‖^2))
  refine ⟨hi.congr eq.symm,?_,?_⟩
  · rw [integral_congr_ae eq,integral_sub (integrable_const _) (hg.const_mul _),
      integral_const,smul_eq_mul,integral_const_mul,reduced]
  · intro b hb
    have id : reduced μ C X p = ∫ s, C - ‖p‖^2*(s/(X+s)) ∂μ := by
      rw [integral_sub (integrable_const _) (hg.const_mul _),
        integral_const,smul_eq_mul,integral_const_mul,reduced]
    rw [id]
    apply integral_mono_ae hi hb
    filter_upwards [hμ] with s hs
    change C - _ ≤ pairEnergy _ _ _ _ _
    rw [pair_gap C p _ hX hs]
    exact le_add_of_nonneg_right (by positivity)


theorem massR_pos (hμ : ∀ᵐ s ∂μ, 0<s) (hm : 0 < μ (Ioi 0)) (hx : 0<X) :
    0 < massR μ X := by
  have hi : Integrable (fun s => (X+s)⁻¹) μ := by
    apply (integrable_const X⁻¹).mono' ((by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards [hμ] with s hs
    rw [norm_eq_abs,abs_of_nonneg (by positivity)]
    simpa using one_div_le_one_div_of_le hx (le_add_of_nonneg_right hs.le)
  apply (integral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · apply hm.trans_le
    apply measure_mono
    intro s hs
    exact (inv_pos.mpr (add_pos hx hs)).ne'
  · filter_upwards [hμ] with s hs
    positivity

variable [MeasurableSpace K] {ν : Measure K} [IsFiniteMeasure ν]
  {x : K → ℝ} {p : K → E} {C : ℝ}

omit [InnerProductSpace ℝ E] in
theorem reduced_integrable (hμ : ∀ᵐ s ∂μ, 0<s)
    (hx : ∀ k, 0 ≤ x k) (mx : Measurable x)
    (hp : ∀ k, ‖p k‖^2 ≤ C) (mp : Measurable fun k => ‖p k‖^2) :
    Integrable (fun k => reduced μ C (x k) (p k)) ν ∧
    ∀ k, 0 ≤ reduced μ C (x k) (p k) := by
  have nonneg (k : K) : 0 ≤ reduced μ C (x k) (p k) := by
    have hc := (sq_nonneg _).trans (hp k)
    have hr : 0 ≤ massR μ (x k) := by
      apply integral_nonneg_of_ae
      filter_upwards [hμ] with s hs
      exact inv_nonneg.mpr (add_nonneg (hx k) hs.le)
    exact le_trans (mul_nonneg (mul_nonneg hc (hx k)) hr)
      (mass_bracket hμ (hx k) (sq_nonneg _) (hp k)).1
  refine ⟨?_,nonneg⟩
  have m : Measurable (fun z : K × ℝ => z.2/(x z.1 + z.2)) := by fun_prop
  have mg : Measurable (fun k => ∫ s, s/(x k+s) ∂μ) :=
    m.stronglyMeasurable.integral_prod_right.measurable
  apply (integrable_const (μ.real univ*C)).mono'
    ((measurable_const.sub (mp.mul mg)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun k => by
    change ‖reduced μ C (x k) (p k)‖ ≤ _
    rw [norm_eq_abs,abs_of_nonneg (nonneg k)]
    exact (mass_bracket hμ (hx k) (sq_nonneg _) (hp k)).2.1

omit [InnerProductSpace ℝ E] in
theorem reduced_strict (hμ : ∀ᵐ s ∂μ, 0<s) (hm : 0 < μ (Ioi 0))
    (hx : ∀ k, 0 ≤ x k) (mx : Measurable x)
    (hp : ∀ k, ‖p k‖^2 ≤ C) (mp : Measurable fun k => ‖p k‖^2)
    (hc : 0<C) (off : 0 < ν {k | 0 < x k}) :
    0 < (∫ k, reduced μ C (x k) (p k) ∂ν) / 2 := by
  obtain ⟨hi,hn⟩ := reduced_integrable (ν := ν) hμ hx mx hp mp
  apply half_pos
  apply (integral_pos_iff_support_of_nonneg hn hi).mpr
  apply off.trans_le
  apply measure_mono
  intro k hk
  exact ((mul_pos (mul_pos hc hk) (massR_pos hμ hm hk)).trans_le
    (mass_bracket hμ (hx k) (sq_nonneg _) (hp k)).1).ne'

/-- ν includes the Fourier power of h and the Fourier normalization. In the
realified transverse fiber, p is the projection of c and C its squared norm.
The variable b is expressed per unit Fourier amplitude, with the phase absorbed. -/
theorem prescribed_minimum (hμ : ∀ᵐ s ∂μ, 0<s)
    (hx : ∀ k, 0 ≤ x k) (mx : Measurable x)
    (hp : ∀ k, ‖p k‖^2 ≤ C) (mp : Measurable fun k => ‖p k‖^2) (ε : ℝ) :
    let e := fun (b : K → ℝ → E) k s =>
      pairEnergy (ε^2*C) (x k) s (ε • p k) (b k s)
    let cost := fun b k => ∫ s, e b k s ∂μ
    IsLeast {v : ℝ | ∃ b, (∀ k, Integrable (e b k) μ) ∧ Integrable (cost b) ν ∧
      v = (∫ k, cost b k ∂ν)/2}
      (ε^2 * ((∫ k, reduced μ C (x k) (p k) ∂ν)/2)) := by
  intro e cost
  let r := fun k s => pairMinResponse (x k) s (ε • p k)
  have h k := pair_minimum hμ (hx k) (ε^2*C) (ε • p k)
  have eq : cost r = fun k => ε^2 * reduced μ C (x k) (p k) := by
    funext k
    change (∫ s, e r k s ∂μ) = _
    exact (h k).2.1.trans (by
      rw [reduced,reduced,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      ring)
  have hi : Integrable (cost r) ν := by
    rw [eq]
    exact (reduced_integrable hμ hx mx hp mp).1.const_mul _
  have val : ε^2 * ((∫ k, reduced μ C (x k) (p k) ∂ν)/2) = (∫ k, cost r k ∂ν)/2 := by
    rw [eq,integral_const_mul,mul_div_assoc]
  refine ⟨⟨r,fun k => (h k).1,hi,val⟩,?_⟩
  rintro _ ⟨b,hb,hbi,rfl⟩
  rw [val]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply integral_mono hi hbi
  intro k
  exact (h k).2.1.le.trans ((h k).2.2 (b k) (hb k))

end UV.MeasuredFinish
