import UV.MagneticConversionClusterDecay

/-! After all independent spatial conservation equations are eliminated, any injective affine routing is allowed, including shifts and arbitrary real changes of basis. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

omit [DecidableEq ι] in
theorem norm_price (p:ι→S):1+‖p‖≤∏ i,(1+‖p i‖):=by
  classical
  have h (s:Finset ι):1≤∏ i∈s,(1+‖p i‖):=by
    simpa using Finset.prod_le_prod (s:=s) (f:=fun _=>(1:ℝ)) (g:=fun i=>1+‖p i‖)
      (fun _ _=>zero_le_one) (fun _ _=>by simp)
  rw [←le_sub_iff_add_le']
  apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (h _))).mpr
  intro i
  rw [le_sub_iff_add_le',←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_left (by positivity) (h _)

omit [DecidableEq ι] in
theorem weight_prod (n:ℕ) (p:ι→S):(∏ i,weight n ‖p i‖)≤weight n ‖p‖:=by
  simp only [weight,Finset.prod_inv_distrib,Finset.prod_pow]
  rw [←one_div,←one_div ((1+‖p‖)^n)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (norm_price p) n)

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [DecidableEq ι] in
theorem affine_majorant (A:E→ₗ[ℝ](ι→S)) (a:Function.Injective A) (p:ι→S) (n:ℕ):
    ∃ K:ℝ,0≤K ∧ ∀ x:E,(∏ i,weight n ‖A x i+p i‖)≤K*weight n ‖x‖:=by
  obtain ⟨C,_,b⟩:=A.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr a)
  have c:=C.coe_nonneg
  let D:=1+(C:ℝ)*(1+‖p‖)
  have d:0≤D:=by unfold D;positivity
  refine ⟨D^n,by positivity,fun x=>?_⟩
  have u:=b.le_mul_dist x 0
  rw [map_zero,dist_zero_right,dist_zero_right] at u
  have e:=norm_sub_le (A x+p) p
  rw [add_sub_cancel_right] at e
  have h:1+‖x‖≤D*(1+‖A x+p‖):=by
    unfold D
    have o:0≤(C:ℝ)*‖p‖*‖A x+p‖:=by positivity
    nlinarith [mul_le_mul_of_nonneg_left e c,norm_nonneg (A x+p)]
  refine (weight_prod n (A x+p)).trans ?_
  rw [weight,weight,←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _


end Cluster
end UV.Conversion
