import UV.ShellHeatMark

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

variable (i : Fin n) {s u a b : ℝ}

theorem M_short_first (j : ℕ) (ha : 0 < a) (hb : 0 < b) {C : ℝ}
    (hc : ∀ x ∈ B n, ∀ z ∈ B n, K.p b x z ≤ C) :
    M K i j a b ≤ vol n * (C*((drift n j)^j*a^j)) := by
  have hi := integral_mono_ae (row_int K i j ha hb) (integrable_const _)
    ((aeB n).mono fun x hx => row_bound K i j ha hb hx (hc x hx))
  simpa only [integral_const,smul_eq_mul,mass_vol] using hi

theorem M_upper (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s > 0, ∀ u ∈ Ioo (0:ℝ) 1,
      M K i j (s*u) (s*(1-u)) ≤ C*(1+s^(-N n))*s^j*(h u)^j := by
  have hn := Nat.zero_lt_of_lt i.isLt
  obtain ⟨D,hD,hd⟩ := K.upper hn
  let b := (1/2:ℝ)^(-N n)
  have hb : 0 < b := by unfold b; positivity
  have hv := vol_pos n
  have hp : 0 < drift n j := by unfold drift; positivity
  let C := vol n * D * (1+b) * (drift n j)^j * 2^j
  refine ⟨C,by unfold C; positivity,?_⟩
  intro s hs
  have bd (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hu' : u ≤ 1/2) :
      M K i j (s*u) (s*(1-u)) ≤ C*(1+s^(-N n))*s^j*(h u)^j := by
    have hs' := mul_pos hs (sub_pos.mpr hu.2)
    have hD' : 1+(s*(1-u))^(-N n) ≤ (1+b)*(1+s^(-N n)) := by
      have ht := Real.rpow_le_rpow_of_exponent_nonpos (by norm_num : (0:ℝ)<1/2)
        (by linarith : (1:ℝ)/2 ≤ 1-u) (neg_nonpos.mpr (N_nonneg n))
      rw [mul_rpow hs.le (sub_nonneg.mpr hu.2.le)]
      have hq : 0 < s^(-N n) := by positivity
      change (1-u)^(-N n) ≤ b at ht
      nlinarith
    have hr : 0 ≤ h u := (hpos hu).le
    have h₁ : s*u ≤ 2*(s*h u) := by
      have : u ≤ 2*h u := by unfold h; nlinarith [hu.1]
      nlinarith
    have h₂ := pow_le_pow_left₀ (mul_pos hs hu.1).le h₁ j
    refine (M_short_first K i j (mul_pos hs hu.1) hs' (hd _ hs')).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hD' hD.le)
      (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (drift n j)^j))
      (by have := hu.1; positivity) (by positivity)) hv.le).trans_eq ?_
    unfold C
    rw [mul_pow 2,mul_pow s]
    ring
  intro u hu
  rcases le_total u (1/2) with h'|h'
  · exact bd u hu h'
  · have hi := bd (1-u) ⟨sub_pos.mpr hu.2,sub_lt_self _ hu.1⟩ (by linarith)
    rw [sub_sub_cancel,show h (1-u)=h u by unfold h; ring] at hi
    simpa only [M,row_comm K i j (s*(1-u))] using hi

end UV.ShellHeat
