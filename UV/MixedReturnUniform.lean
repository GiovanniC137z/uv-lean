import UV.MixedPairRow

/-! Uniform return density including the transition r = √(u+v).
The charged and neutral regimes have the same endpoint power. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.MixedReturn

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

open UV.ChargedBridge UV.NeutralGaussian
variable {j : AngularCharge} (b : ChargedBasis j) {u v x : ℝ}

def ret (t x : ℝ) := min 1 (x^4/t^2)
def C : ℝ := 16*6144 + 8*upper*6144

theorem C_pos : 0<C := by have := upper_pos;unfold C; positivity

theorem ret_pos {t : ℝ} (ht : 0<t) (hx : 0<x) : 0<ret t x := by unfold ret;positivity

theorem ret_one {t : ℝ} (ht : 0<t) (h : t≤x^2) : ret t x=1 := by
  unfold ret
  apply min_eq_left
  rw [le_div_iff₀ (by positivity),one_mul,show x^4=(x^2)^2 by ring]
  exact pow_le_pow_left₀ ht.le h _

theorem u_long (S : NormalWordSpectra) (hu : 0<u) (hv : 0<v)
    (hx : x∈J) (h : v≤u) (ht : u+v≤1) :
    density b S u v x ≤ (16*6144)/√(u+v) * ret (u+v) x * env u x := by
  apply (row_u b S hu hv hx h).trans
  have he := env_pos u x
  have hs : u≤2*(u/2) := by linarith
  rcases le_total (u+v) (x^2) with h₁|h₁
  · rw [ret_one (by positivity) h₁]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (survival_env_lin b (half_pos hu) hx hs) (by positivity)) (by positivity))
    field_simp
    norm_num
  have ht' := add_pos hu hv
  have hlt : x^4 ≤ (u+v)^2 := by simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg x) h₁ 2
  have h2 : (u+v)^2≤1 := pow_le_one₀ ht'.le ht
  have h3 : x^4≤2*u := hlt.trans ((pow_le_of_le_one ht'.le ht (by decide)).trans (by linarith))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (tiny_survival b (half_pos hu) hx hs h3) (by positivity)) (by positivity))
  have hd : x^4≤ret (u+v) x := le_min (hlt.trans h2)
    (le_div_self (by positivity) (by positivity) h2)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) he.le)
  exact le_of_eq (by ring)

theorem v_long (S : NormalWordSpectra) (hu : 0<u) (hv : 0<v)
    (hx : x∈J) (h : u≤v) :
    density b S u v x ≤ (8*upper*6144)/√(u+v) * ret (u+v) x * env u x := by
  have hp := upper_pos
  have he := env_pos u x
  rcases le_total (u+v) (x^2) with h₁|h₁
  · rw [ret_one (by positivity) h₁]
    apply (row_v b S hu hv hx h).trans
    apply le_trans (mul_le_mul_of_nonneg_left
      (survival_env_lin b hu hx (by linarith : u≤2*u)) (by positivity))
    field_simp
    norm_num
  have hlt : x^4 ≤ (u+v)^2 := by simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg x) h₁ 2
  rw [ret,min_eq_right ((div_le_one (by positivity)).mpr hlt)]
  apply (row_v_power b S hu hv hx h).trans
  apply le_trans (mul_le_mul_of_nonneg_left (norm_row_env b hu hx) (by positivity))
  exact le_of_eq (by ring)

theorem integrated_return (S : NormalWordSpectra) (hu : 0<u) (hv : 0<v)
    (ht : u+v≤1) (hx : x∈J) :
    density b S u v x ≤ C/√(u+v)*ret (u+v) x*env u x := by
  have hr := ret_pos (add_pos hu hv) hx.1
  have he := env_pos u x
  have hp := upper_pos
  rw [C,add_div,add_mul,add_mul]
  rcases le_total u v with h|h
  · exact le_add_of_nonneg_of_le (by positivity) (v_long b S hu hv hx h)
  exact le_add_of_le_of_nonneg (u_long b S hu hv hx h ht) (by positivity)

end UV.MixedReturn
