import UV.ClosedReturnHoppingLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The four-hop determinant signs and the connected fourth-order
subtraction. These identities apply once the raw hopping germ is given. -/
noncomputable section
namespace UV.ClosedReturn
open Real Filter Set
open scoped Topology

/-- In the product of particle and hole two-site antisymmetric
contractions, the two matching permutations are positive and the two
mismatched permutations are negative. -/
theorem exchange_fermion_pairings {𝕜 : Type*} [CommRing 𝕜] (P H : Matrix (Fin 2) (Fin 2) 𝕜) :
    P.det*H.det =
      P 0 0*P 1 1*(H 0 0*H 1 1) + P 0 1*P 1 0*(H 0 1*H 1 0) -
      P 0 0*P 1 1*(H 0 1*H 1 0) - P 0 1*P 1 0*(H 0 0*H 1 1) := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]; ring

private def logResidual (x : ℝ) := (log (1+x)-x+x^2/2)/x^2

private theorem log_residual_zero : Tendsto logResidual (𝓝 0) (𝓝 0) := by
  have li : Tendsto (fun x : ℝ => |x|/(1-|x|)) (𝓝 0) (𝓝 0) := by
    have h := continuous_abs.continuousAt (x:=(0:ℝ))
    simpa using h.tendsto.div (tendsto_const_nhds.sub h.tendsto) (by norm_num : (1:ℝ)-|0|≠0)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ li
  have small : ∀ᶠ x : ℝ in 𝓝 0, |x|<1 := continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [small] with x hx
  by_cases hz : x=0
  · simp [logResidual,hz]
  have logbound := abs_log_sub_add_sum_range_le (x:=-x) (by simpa using hx) 2
  norm_num [Finset.sum_range_succ] at logbound
  have eqn : -x+x^2/2+log (1+x)=log (1+x)-x+x^2/2 := by ring
  rw [eqn] at logbound
  rw [logResidual,abs_div,abs_pow]
  apply (div_le_div_of_nonneg_right logbound (sq_nonneg |x|)).trans_eq
  field_simp [sub_ne_zero.mpr (ne_of_gt (show 1>|x| from hx)),abs_ne_zero.mpr hz]

/-- For a normalized raw partition with measured second and fourth
hopping coefficients a and b, the fourth coefficient of its logarithm
is b−a²/2. A fourth-order asymptotic suffices. -/
theorem exchange_fourth_hopping_log (Z : ℝ→ℝ) (a b : ℝ)
    (raw : Tendsto (fun g => (Z g-1-a*g^2)/g^4) (𝓝[≠] 0) (𝓝 b)) :
    Tendsto (fun g => (log (Z g)-a*g^2)/g^4) (𝓝[≠] 0) (𝓝 (b-a^2/2)) := by
  let B := fun g : ℝ => (Z g-1-a*g^2)/g^4
  let v := fun g : ℝ => a+g^2*B g
  let u := fun g : ℝ => g^2*v g
  have id₀ : Tendsto (fun g : ℝ => g) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:={0}ᶜ))
  have hv : Tendsto v (𝓝[≠] 0) (𝓝 a) := by
    simpa [v,B] using ((id₀.pow 2).mul raw).const_add a
  have hu : Tendsto u (𝓝[≠] 0) (𝓝 0) := by simpa [u] using (id₀.pow 2).mul hv
  have base := (raw.sub ((hv.pow 2).div_const 2)).add ((log_residual_zero.comp hu).mul (hv.pow 2))
  simp only [zero_mul,add_zero] at base
  apply base.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change g≠0 at hg
  have link : Z g=1+u g := by dsimp [u,v,B]; field_simp; ring
  have remn : logResidual (u g)*(u g)^2=log (1+u g)-u g+(u g)^2/2 := by
    by_cases zero : u g=0
    · simp [zero,logResidual]
    · exact div_mul_cancel₀ _ (pow_ne_zero _ zero)
  change B g-v g^2/2+logResidual (u g)*v g^2=(log (Z g)-a*g^2)/g^4
  rw [eq_div_iff (pow_ne_zero _ hg),link]
  change logResidual (u g)*(g^2*v g)^2=_ at remn
  have value : v g=a+g^2*B g := rfl
  change _=log (1+g^2*v g)-a*g^2
  change _=log (1+g^2*v g)-g^2*v g+(g^2*v g)^2/2 at remn
  linear_combination remn - g^2*value

end UV.ClosedReturn
