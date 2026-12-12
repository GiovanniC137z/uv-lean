import UV.RadFinishNormal

/-! Optical pair hops for arbitrary finite strength, including spin singular
values and unit angular characters. The small constant belongs to the
resolvent shift, not to the coupling. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate Topology ENNReal
namespace UV.RadFinish
open SectorPlane

variable {I N X : Type} [MeasurableSpace X] {μ : Measure X}
  {S : Slots I} {R : Normal N μ}

structure Hop (S : Slots I) (R : Normal N μ) where
  h : I → X → ℂ
  measurable : ∀ i, Measurable (h i)
  C : ℝ
  pos : 0 < C
  bound : ∀ i, ∀ᵐ x ∂μ, ‖h i x‖ ≤ C*(1+‖S.k i‖)*exp (-(R.a x ^ 2 * ‖S.k i‖^2))

/-- A pair-creation amplitude in its fixed singular-vector basis.
For a scalar hop take σ=1. The isotropic derivative hop uses σ=|k|. -/
def optical (S : Slots I) (R : Normal N μ) (g : ℝ) (σ : I → ℝ)
    (hσ : ∀ i, |σ i| ≤ 1+‖S.k i‖) (phase : X → ℂ) (hm : Measurable phase)
    (hu : ∀ x, ‖phase x‖ = 1) : Hop S R where
  h i x := ((g*σ i*exp (-(R.a x ^ 2 * ‖S.k i‖^2)) : ℝ) : ℂ) * phase x
  measurable := by intro i; have := R.measurable; fun_prop
  C := 1+|g|
  pos := by positivity
  bound := by
    intro i
    apply ae_of_all
    intro x
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (hσ i) (abs_nonneg _) (by positivity))
      (exp_pos _).le

theorem tail_pos (k : Spatial) : 0 < tail k := by unfold tail; positivity

private theorem heat_bound {a q C ε : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hC : 0 < C) (hε : 0 < ε) :
    C*(1+q)^5*exp (-(a^2*q^2)) ≤ ε/a^6+C*(1+(1+192*C/ε))^5 := by
  rcases le_total q (1+192*C/ε) with hl|hl
  · apply le_add_of_nonneg_of_le (by positivity)
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ C*(1+q)^5)
      (exp_le_one_iff.mpr (by simp; positivity : -(a^2*q^2) ≤ 0))).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 5) hC.le
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hq1 : 1 ≤ q := le_trans (le_add_of_nonneg_right (by positivity)) hl
    have hp : 0 < q := by linarith
    have hprod : 192*C ≤ q*ε := (div_le_iff₀ hε).mp (by linarith)
    have he := Real.pow_div_factorial_le_exp (a^2*q^2) (by positivity) 3
    norm_num at he
    rw [exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (exp_pos _) (by positivity)).mpr
    have hn : (1+q)^5 ≤ (2*q)^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    calc
      _ ≤ C*(2*q)^5*a^6 := by gcongr
      _ = (192*C) * (a^6*q^5/6) := by ring
      _ ≤ (q*ε) * (a^6*q^5/6) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = ε*((a^2*q^2)^3/6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he hε.le

structure Shift (P : Hop S R) where
  L : ℝ
  large : 1 ≤ L
  ε : ℝ
  ep : 0 < ε
  D : ℝ
  dp : 0 < D
  small : 4 * ((ε*R.C+D*L⁻¹) * ∑' i, tail (S.k i)) < 1
  bound : ∀ i, ∀ᵐ x ∂μ, ‖P.h i x‖ ≤ tail (S.k i) * (ε / (R.a x)^6 + D)

theorem shift_exists (P : Hop S R) : Nonempty (Shift P) := by
  let t := ∑' i, tail (S.k i)
  have ht : 0 ≤ t := tsum_nonneg fun i => (tail_pos _).le
  let ε := 1/(16*R.C*(1+t))
  have hc := R.Cpos
  have hε : 0 < ε := by unfold ε; positivity
  let D := P.C*(1+(1+192*P.C/ε))^5
  have hp := P.pos
  have hd : 0 < D := by unfold D; positivity
  let L := 1+16*D*(1+t)
  have hl : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨⟨L,hl,ε,hε,D,hd,?_,?_⟩⟩
  · change 4*((ε*R.C+D*L⁻¹)*t)<1
    have h₁ : ε*R.C*t < 1/16 := by
      unfold ε
      field_simp
      linarith
    have h₂ : D*L⁻¹*t < 1/16 := by
      have hp : 0 < L := by linarith
      field_simp
      unfold L
      nlinarith
    linarith
  · intro i
    filter_upwards [P.bound i,R.range] with x hx hr
    apply hx.trans
    rw [tail,one_div,le_inv_mul_iff₀ (by positivity)]
    convert heat_bound hr.1 (norm_nonneg (S.k i)) P.pos hε using 1
    ring

namespace Shift

variable {P : Hop S R} (T : Shift P) (m : ℝ)

def cap : ℝ := T.ε*R.C + T.D*T.L⁻¹
theorem cap_pos : 0 < T.cap := by
  have := T.ep
  have := T.dp
  have := R.Cpos
  have : 0 < T.L := lt_of_lt_of_le zero_lt_one T.large
  unfold cap
  positivity

def cost (x : Pair I N) (d : Finset I) (t : X) :=
  (T.ε / R.a t ^ 6 + T.D) * ‖wave S R m T.large x d t‖^2

theorem cost_bound (x : Pair I N) (d : Finset I) :
    Integrable (T.cost m x d) μ ∧
    (∫ t, T.cost m x d t ∂μ) ≤ T.cap * ‖row x d‖^2 := by
  let u := wave S R m T.large x d
  have hu := wave_hardy S R m T.large x d
  have hn := wave_norm S R m T.large x d
  have he : T.cost m x d =
      fun t => T.ε * (‖u t‖^2 / R.a t ^ 6) + T.D * ‖u t‖^2 := by
    funext t
    unfold cost u
    ring
  rw [he]
  refine ⟨(hu.1.const_mul _).add (hn.1.const_mul _), ?_⟩
  rw [integral_add (hu.1.const_mul _) (hn.1.const_mul _), integral_const_mul,
    integral_const_mul, cap, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hu.2 T.ep.le)
    (mul_le_mul_of_nonneg_left hn.2 T.dp.le)

end Shift
end UV.RadFinish
