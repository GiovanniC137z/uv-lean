import UV.PhotonLimitSequence

/-! Photon coordinates live on their own probability spaces. Use laws of linear combinations and their L² norms so that covariance can be recovered without differentiating a limiting characteristic function. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


structure Law where
  Ω:Type
  space:MeasurableSpace Ω
  μ:@Measure Ω space
  prob:@IsProbabilityMeasure Ω space μ

attribute [instance] Law.space Law.prob

namespace Law
variable (D:Law)

abbrev H:=Lp ℝ 2 D.μ

def mean (x:D.H):=∫ a,x a ∂D.μ
def weyl (x:D.H):=∫ a,SlabPhoton.Vacuum.character (x a) ∂D.μ

theorem l2 (x:D.H):‖x‖^2=∫ a,x a ^2 ∂D.μ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem pair (x y:D.H):⟪x,y⟫=∫ a,x a*y a ∂D.μ:=by
  rw [L2.inner_def]
  rw [←L2.inner_def,real_inner_comm,L2.inner_def]
  rfl

theorem sq_int (x:D.H):Integrable (fun a=>x a ^2) D.μ:=
  (memLp_two_iff_integrable_sq (Lp.memLp x).1).mp (Lp.memLp x)

theorem first (x:D.H):Integrable (fun a=>x a) D.μ:=(Lp.memLp x).integrable (by norm_num)

theorem mean_abs (x:D.H): (∫ a,‖x a‖ ∂D.μ)≤‖x‖:=by
  let y:D.H:=(Lp.memLp x).norm.toLp _
  let v:D.H:=(memLp_const (μ:=D.μ) (p:=2) (1:ℝ)).toLp _
  have a:(y:D.Ω→ℝ)=ᵐ[D.μ] fun i=>‖x i‖:=MemLp.coeFn_toLp _
  have b:(v:D.Ω→ℝ)=ᵐ[D.μ] fun _=>1:=MemLp.coeFn_toLp _
  have n:‖y‖=‖x‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [D.l2,D.l2]
    apply integral_congr_ae
    filter_upwards [a] with i h
    rw [h,Real.norm_eq_abs,sq_abs]
  have m:‖v‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [D.l2]
    calc
      _=∫ _i,(1:ℝ)^2 ∂D.μ:=by
        apply integral_congr_ae
        filter_upwards [b] with i h
        rw [h]
      _=1^2:=by simp [Measure.real]
  have h:=real_inner_le_norm y v
  rw [D.pair,n,m,mul_one] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [a,b] with i k l
  rw [k,l,mul_one]

theorem mean_dist (x y:D.H):dist (D.mean x) (D.mean y)≤dist x y:=by
  rw [mean,mean,dist_eq_norm,dist_eq_norm,←integral_sub (D.first x) (D.first y)]
  refine (norm_integral_le_integral_norm _).trans
    ((le_of_eq (integral_congr_ae ?_)).trans (D.mean_abs (x-y)))
  filter_upwards [Lp.coeFn_sub x y] with i h
  rw [h,Pi.sub_apply]

end Law
end UV.PhotonLimit
