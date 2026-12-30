import UV.LogLiftIntegral

/-! Upper bound with a moving spherical cap. Keeping the logarithm in its height isolates the second coefficient of the lattice determinant. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



def cap (t : ℝ) (x : V) := max (t-‖x‖^2) 0
def level (L : ℝ) := 1+log L/L

theorem level_pos (hL : 1≤L) : 0<level L :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (log_nonneg hL) (zero_le_one.trans hL))

theorem cap_integral {t : ℝ} (h : 0<t) :
    Integrable (cap t) ∧ (∫ x,cap t x)=t^3*(π^2/6) := by
  have eq : (fun x : V => cap t (sqrt t • x)) = fun x => t * max (1-‖x‖^2) 0 := by
    funext x
    rw [cap,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt h.le,
      mul_max_of_nonneg _ _ h.le,mul_zero,mul_sub,mul_one]
  have hh := Measure.integral_comp_smul volume (cap t) (sqrt t)
  rw [eq,integral_const_mul,profile_integral_value,finrank_euclideanSpace,Fintype.card_fin,
    show sqrt t^4=t^2 by rw [show sqrt t^4=(sqrt t^2)^2 by ring,sq_sqrt h.le],
    abs_of_pos (by positivity),smul_eq_mul] at hh
  have hi : (∫ x,cap t x)=t^3*(π^2/6) := by
    field_simp at hh
    linarith only [hh]
  exact ⟨Integrable.of_integral_ne_zero (hi.trans_ne (by positivity)),hi⟩

theorem upper_scalar (hL : 1≤L) {s : ℝ} (hs : 0≤s) :
    profile L s ≤ max (level L-s) 0+s/L := by
  have hl := zero_lt_one.trans_le hL
  let u := max (level L-s) 0
  have hp : 1 ≤ exp (L*u) := one_le_exp (mul_nonneg hl.le (le_max_right ..))
  have he : L*exp (L*(1-s)) ≤ exp (L*u) := by
    rw [←exp_log hl,←exp_add,exp_le_exp,exp_log hl]
    have h := mul_le_mul_of_nonneg_left (show level L-s≤u from le_max_left ..) hl.le
    unfold level at h
    rw [mul_sub,mul_add,mul_div_cancel₀ _ hl.ne'] at h
    linarith only [h]
  have ht : 1+L*s*exp (L*(1-s)) ≤ exp (L*u)*(1+s) := by
    linarith only [hp,mul_le_mul_of_nonneg_left he hs]
  have hb := log_le_log (by positivity) ht
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp] at hb
  unfold profile
  rw [div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
  change _ ≤ u*L+s
  linarith only [hb, log_le_sub_one_of_pos (show 0<1+s by positivity)]

theorem cap_near (hL : 2≤L) {x y : V} (hy : ‖y-x‖ ≤ 1/L) (hx : ‖x‖≤2) :
    profile L (‖y‖^2) ≤ cap (level L) x + 14/L := by
  have hl : 0<L := by linarith
  have h1 := (norm_sub_norm_le y x).trans hy
  have h2 : ‖x‖-‖y‖ ≤ 1/L := (norm_sub_norm_le x y).trans (by rwa [norm_sub_rev])
  have hy' : ‖y‖≤3 := by linarith [show 1/L≤1 by rw [div_le_iff₀ hl];linarith]
  have hxy : ‖x‖^2-‖y‖^2≤5/L := by
    have hp := mul_le_mul h2 (show ‖x‖+‖y‖≤5 by linarith) (by positivity) (by positivity)
    rw [show 5/L = 1/L*5 by ring]
    linarith only [hp]
  refine (upper_scalar (by linarith) (sq_nonneg _)).trans ?_
  rw [show (14:ℝ)/L=5/L+9/L by ring,←add_assoc]
  apply add_le_add _ (div_le_div_of_nonneg_right (by nlinarith [norm_nonneg y]) hl.le)
  exact max_le (by unfold cap; linarith only [hxy,le_max_left (level L-‖x‖^2) 0])
    (add_nonneg (le_max_right ..) (by positivity))

end UV.LogProfile
