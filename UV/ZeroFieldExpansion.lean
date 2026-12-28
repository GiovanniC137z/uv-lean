import UV.ZeroFieldLift
import UV.ZeroFieldMoment

/-! The moments computed from the continuous and discrete spectra determine the
translated magnetic coefficients. The norm estimate on the normal terms is
the remaining input to the Banach-valued sum. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy
open scoped ENNReal Topology InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000

variable (D : Expansion) {M K b t : ℝ}

def Expansion.weights (b t : ℝ) (k : ℕ) := b^(k+2)*D.coeff k*t^k

theorem Expansion.at_clock {x : ℝ} (ht : 0<t) (hx : 0<x)
    (h : |b*(t*x)|<D.radius) :
    HasSum (fun k => D.weights b t k*x^k) (scalarMagneticLoss b (t*x)) := by
  refine (D.evaluate (mul_pos ht hx) h).congr_fun ?_
  intro k
  rw [Expansion.weights,mul_pow,mul_assoc]

theorem Expansion.budget (ht : 0<t) (hK : 0<K) (hKM : K<M)
    (h : |b*(t*(M+K))|<D.radius) :
    Summable (budget M K (D.weights b t)) := by
  have hM := hK.trans hKM
  apply budget_sum hM.le hK.le
  refine (D.at_clock ht (add_pos hM hK) h).summable.norm.congr ?_
  intro k
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0≤(M+K)^k)]

theorem Expansion.translate_eq (ht : 0<t) (hK : 0<K) (hKM : K<M)
    (h : |b*(t*(M+K))|<D.radius) :
    translate M (D.weights b t)=momentLoss b M t := by
  have hw := D.budget ht hK hKM h
  apply series_identify (f:=fun y => scalarMagneticLoss b (t*(M-y)))
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) hK] with y hy
    have hp : |y|<K := by simpa using hy
    have h₁ := sub_pos.mpr ((le_abs_self y).trans_lt (hp.trans hKM))
    have h₂ : M-y≤M+K := by linarith [(abs_lt.mp hp).1]
    have h₃ : |b*(t*(M-y))|<D.radius := by
      apply lt_of_le_of_lt _ h
      rw [abs_mul,abs_mul b,abs_of_pos (mul_pos ht h₁),abs_of_pos
        (mul_pos ht (h₁.trans_le h₂))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ ht.le) (abs_nonneg _)
    rw [←(D.at_clock ht h₁ h₃).tsum_eq]
    exact scalar_translation hK hw hp.le
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (hK.trans hKM)] with y hy
  exact loss_sum b ht (by simpa using hy)

theorem Expansion.lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℕ → E} {C : ℝ}
    (ht : 0<t) (hK : 0<K) (hKM : K<M) (ha : ∀ n,‖A n‖≤C*K^n)
    (h : |b*(t*(M+K))|<D.radius) :
    HasSum (fun k => b^(k+2) • ((D.coeff k*t^k) • word M A k))
      (∑' n,momentLoss b M t n • A n) := by
  rw [←D.translate_eq ht hK hKM h]
  refine (lift_identity hK (D.budget ht hK hKM h) ha).congr_fun ?_
  intro k
  simp only [Expansion.weights,mul_smul]

theorem moment_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℕ → E} {C : ℝ}
    (ht : 0<t) (hK : 0<K) (hKM : K<M) (ha : ∀ n,‖A n‖≤C*K^n) :
    Tendsto (fun b : ℝ => (b^2)⁻¹ • ∑' n,momentLoss b M t n • A n)
      (𝓝[≠] 0) (𝓝 (scalarMagneticQuadratic • A 0)) := by
  let V (k : ℕ) := (analyticLoss.coeff k*t^k) • word M A k
  let P : FormalMultilinearSeries ℝ ℝ E :=
    fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (V k)
  have he (k : ℕ) : P.coeff k=V k := by
    simp [P,FormalMultilinearSeries.coeff,ContinuousMultilinearMap.mkPiRing_apply]
  let g (b : ℝ) := if b=0 then scalarMagneticQuadratic • A 0
    else (b^2)⁻¹ • ∑' n,momentLoss b M t n • A n
  have h₀ : g 0=scalarMagneticQuadratic • A 0 := if_pos rfl
  have hp : HasFPowerSeriesAt g P 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    have hu : ∀ᶠ b : ℝ in 𝓝 0, |b*(t*(M+K))|<analyticLoss.radius := by
      have hc : Continuous (fun b : ℝ => |b*(t*(M+K))|) := by fun_prop
      exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using analyticLoss.pos))
    filter_upwards [hu] with b hb
    simp only [zero_add,he]
    by_cases hz : b=0
    · subst b
      rw [h₀]
      have hh : HasSum (fun k : ℕ => (0:ℝ)^k • V k) (V 0) := by
        simpa using (finite_row (k:=0) (f:=fun k => (0:ℝ)^k • V k)
          (fun k hk => by simp [zero_pow hk.ne']))
      simpa [V,word,shiftTerm,analyticLoss.leading] using hh
    rw [show g b=_ from if_neg hz]
    refine ((analyticLoss.lift ht hK hKM ha hb).const_smul (b^2)⁻¹).congr_fun ?_
    intro k
    rw [pow_add,mul_comm _ (b^2),←mul_smul ((b^2)⁻¹),inv_mul_cancel_left₀ (pow_ne_zero 2 hz)]
  have hh := hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  rw [h₀] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact if_neg (show b≠0 from hb)

end UV.HorizontalField
