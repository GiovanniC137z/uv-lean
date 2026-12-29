import UV.RelativisticFlightParts

/-! Undo the frequency normalization on the discrete transform. Vanishing primitive bounds are allowed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def K (n:ℕ) (T:ℝ):=2^(2*n)*(exp (growth n*T)+exp (growth n*T))
theorem K_nn (n:ℕ) (T:ℝ):0≤K n T:=by unfold K;positivity

theorem diff_scaled (hm:0<m) (h:0<T) (p:S) (N:ℕ)
    {a:ℕ→ℂ} {B:ℝ} (b:∀ i,‖a i‖≤B) {n:ℕ} (hn:0<n):
    (∫⁻ w,ENNReal.ofReal (‖diffSum (node T N) a p (4^N) w‖^(2*n)) ∂law m T)≤
    ENNReal.ofReal ((B*(1+‖p‖))^(2*n)*K n T):=by
  have bp:0≤B:=(norm_nonneg _).trans (b 0)
  let R:=B*(1+‖p‖)
  have rp:0≤R:=by unfold R;positivity
  let c:=fun i=>a i/(R:ℂ)
  have q (i):‖c i‖*(1+‖p‖)≤1:=by
    rw [show c i=a i/(R:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg rp,div_mul_eq_mul_div]
    by_cases r:R=0
    · simp [r]
    exact (div_le_one (rp.lt_of_ne (Ne.symm r))).mpr
      (mul_le_mul_of_nonneg_right (b i) (by positivity))
  have u (i):a i=(R:ℂ)*c i:=by
    by_cases w:B=0
    · have e:=b i
      rw [w] at e
      have g:=norm_eq_zero.mp (le_antisymm e (norm_nonneg _))
      simp [c,g]
    exact (mul_div_cancel₀ (a i) (show (R:ℂ)≠0 by unfold R;exact_mod_cast (by positivity: B*(1+‖p‖)≠0))).symm
  have e (w):‖diffSum (node T N) a p (4^N) w‖^(2*n)=
      R^(2*n)*‖diffSum (node T N) c p (4^N) w‖^(2*n):=by
    have j:diffSum (node T N) a p (4^N) w=(R:ℂ)*diffSum (node T N) c p (4^N) w:=by
      rw [diffSum,diffSum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _=>by rw [←mul_assoc,←u]
    rw [j,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp,mul_pow]
  have o:=diff_complex hm (node_mono h N) (node_zero T N) q _ (node_end T N) hn
  simp_rw [e,ENNReal.ofReal_mul (pow_nonneg rp _)]
  rw [lintegral_const_mul _ ((diffSum_m ..).norm.pow_const _).ennreal_ofReal]
  rw [ENNReal.ofReal_mul (pow_nonneg (show 0≤B*(1+‖p‖) from rp) _)]
  exact mul_le_mul_of_nonneg_left o bot_le


end UV.Flight
