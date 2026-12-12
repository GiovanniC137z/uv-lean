import UV.ShellHeatSew

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

variable (i : Fin n) {a b : ℝ}

def β (n : ℕ) := ENNReal.ofReal (vol n)⁻¹ • μ n
def pβ (a : ℝ) (x z : V n) := vol n*K.p a x z
def marked (j : ℕ) (a b : ℝ) :=
  ∫ x, ∫ z, pβ K a x z * pβ K b z x * |sin ((x i-z i)/2)|^(2*j) ∂β n ∂β n

theorem beta_integral (f : V n → ℝ) :
    (∫ x, f x ∂β n) = (vol n)⁻¹ * ∫ x, f x ∂μ n := by
  rw [β,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (vol_pos n).le),smul_eq_mul]

theorem beta_one (n : ℕ) : (∫ _ : V n, (1:ℝ) ∂β n) = 1 := by
  rw [beta_integral,integral_const,smul_eq_mul,mass_vol,mul_one, inv_mul_cancel₀ (vol_pos n).ne']

theorem mass_beta (ha : 0 < a) (hx : x ∈ B n) : (∫ z, pβ K a x z ∂β n) = 1 := by
  unfold pβ
  rw [beta_integral,integral_const_mul,K.mass _ ha x hx, mul_one, inv_mul_cancel₀ (vol_pos n).ne']

theorem normalized_trace (j : ℕ) (ha : 0 < a) (hb : 0 < b) :
    marked K i j a b = M K i j a b := by
  rw [M_return K i j ha hb,marked,beta_integral,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [beta_integral,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have := vol_pos n
  unfold pβ
  field_simp

theorem short_mark (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioo (0:ℝ) 1,
      marked K i j (s*u) (s*(1-u)) ≤ C*s^(-N n)*(s*h u)^j := by
  obtain ⟨C,hC,hb⟩ := M_upper K i j
  refine ⟨2*C,by positivity,?_⟩
  intro s hs u hu
  rw [normalized_trace K i j (mul_pos hs.1 hu.1) (mul_pos hs.1 (sub_pos.mpr hu.2)),mul_pow]
  have := one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2 (neg_nonpos.mpr (N_nonneg n))
  refine (hb s hs.1 u hu).trans ?_
  rw [←mul_assoc]
  have hs' := hs.1
  have hu' := hpos hu
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith

theorem M_one_le (ha : 0 < a) (hb : 0 < b) : M K i 1 a b ≤ M K i 0 a b := by
  apply integral_mono (row_int K i 1 ha hb) (row_int K i 0 ha hb)
  intro x
  apply integral_mono (int_mark K i ha hb 1 x) (int_mark K i ha hb 0 x)
  intro z
  unfold integrand mark
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (K.pos _ ha _ _) (K.pos _ hb _ _))
  simp only [mul_zero,pow_zero,mul_one]
  nlinarith [sq_nonneg (cos ((z i-x i)/2)),sin_sq_add_cos_sq ((z i-x i)/2)]

theorem joint_all (j : ℕ) {d : ℝ} (hd : 0 < d) :
    Integrable (sewn K i j d) (times.prod volume) ↔ 2+(n:ℝ)/2 < j := by
  cases j with
  | succ j => exact joint K i hd (Nat.succ_pos _)
  | zero =>
    have hn : ¬ (2+(n:ℝ)/2 < (0:ℕ)) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    refine iff_of_false ?_ hn
    intro hz
    have hi : Integrable (sewn K i 1 d) (times.prod volume) := by
      refine hz.mono' (sewn_meas K i _ _).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_time] with w hw
      have ht : 0 < w.1.1 := hw.1
      have hu : w.1.2 ∈ Ioo (0:ℝ) 1 := hw.2
      have hh := hpos hu
      rw [Real.norm_of_nonneg (show 0 ≤ sewn K i 1 d w from block_pos K i 1 hd ht hu _)]
      exact mul_le_mul_of_nonneg_left (M_one_le K i (mul_pos (mul_pos hd ht) hu.1)
        (mul_pos (mul_pos hd ht) (sub_pos.mpr hu.2))) (by positivity)
    have := (joint K i hd (by decide : (0:ℕ)<1)).mp hi
    push_cast at this
    linarith [Nat.cast_nonneg (α:=ℝ) n]

end UV.ShellHeat
