import UV.PhotonLimitControl

/-! A moment comparison for bounded continuous functions below the fourth power yields a uniform L² tail for the original unbounded observables. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


def clamp (n:ℕ) (x:ℝ):=max (-quota n) (min (quota n) x)
def excess (n:ℕ) (x:ℝ):=quota n^2*(x-clamp n x)^2

theorem quota_pos (n:ℕ):0<quota n:=by unfold quota;positivity

theorem clamp_c (n:ℕ):Continuous (clamp n):=by unfold clamp;fun_prop

theorem in_frame (n:ℕ) (x:ℝ):clamp n x∈Icc (-quota n) (quota n):=
  ⟨le_max_left ..,max_le (by linarith [quota_pos n]) (min_le_left ..)⟩

theorem excess_le (n:ℕ) (x:ℝ):excess n x≤x^4:=by
  have p:=quota_pos n
  have e:quota n*|x-clamp n x|≤x^2:=by
    rcases le_total (quota n) x with h|h
    · rw [clamp,min_eq_left h,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤x)]
    rw [clamp,min_eq_right h]
    rcases le_total (-quota n) x with l|l
    · rw [max_eq_right l,sub_self,abs_zero,mul_zero];positivity
    rw [max_eq_left l,abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (by linarith : 0≤ -x)]
  have h:=pow_le_pow_left₀ (by positivity) e 2
  rwa [mul_pow,sq_abs,←pow_mul] at h

theorem Controlled.tail {P:Law} {x:P.H} {b B:ℝ} (h:Controlled P x b)
    (p:0≤B) (w:b≤B^2):Tail P x B:=by
  intro n
  let y:P.Ω→Icc (-quota n) (quota n):=fun a=>⟨_,in_frame n (x a)⟩
  have m:Measurable y:=((clamp_c n).measurable.comp
    (Lp.stronglyMeasurable x).measurable).subtype_mk
  let v:=read P m ⟨_,continuous_subtype_val⟩
  refine ⟨y,m,?_⟩
  have q:=quota_pos n
  rw [dist_eq_norm,le_div_iff₀ q,mul_comm]
  apply le_of_sq_le_sq _ p
  change (quota n*‖x-v‖)^2≤_
  rw [mul_pow,P.l2,←integral_const_mul]
  have i:Integrable (fun a=>quota n^2*((x-v) a)^2) P.μ:=(P.sq_int _).const_mul _
  have e (a:P.Ω):0≤quota n^2*((x-v) a)^2:=by positivity
  have g: (fun a=>quota n^2*((x-v) a)^2)=ᵐ[P.μ] (fun a=>excess n (x a)):=by
    filter_upwards [Lp.coeFn_sub x v,reads P m ⟨_,continuous_subtype_val⟩] with a c d
    rw [c,Pi.sub_apply,show v a=clamp n (x a) from d]
    rfl
  have c:Continuous (excess n):=continuous_const.mul ((continuous_id.sub (clamp_c n)).pow 2)
  let f (j:ℕ) (a:P.Ω):=min (j:ℝ) (excess n (x a))
  have t:Tendsto (fun j=>∫ a,f j a ∂P.μ) atTop (𝓝 (∫ a,quota n^2*((x-v) a)^2 ∂P.μ)):=by
    refine tendsto_integral_of_dominated_convergence _ ?_ i ?_ ?_
    · intro j
      exact (measurable_const.min (c.measurable.comp
        (Lp.stronglyMeasurable x).measurable)).aestronglyMeasurable
    · intro j
      filter_upwards [g] with a z
      dsimp only [f];rw [←z,Real.norm_of_nonneg (le_min (by positivity) (e a))]
      exact min_le_right ..
    filter_upwards [g] with a z
    rw [z]
    exact tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (excess n (x a)))).mono fun _ l=>(min_eq_right l).symm)
  refine (le_of_tendsto' t (b:=b) (fun j=>?_)).trans w
  have r (a:ℝ):‖min (j:ℝ) (excess n a)‖=min (j:ℝ) (excess n a):=
    Real.norm_of_nonneg (le_min (by positivity) (by unfold excess;positivity))
  exact h _ (continuous_const.min c) (fun a=>(r a).trans_le
    ((min_le_right ..).trans (excess_le n a))) ⟨j,fun a=>(r a).trans_le (min_le_left ..)⟩


end UV.PhotonLimit
