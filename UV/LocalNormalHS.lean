import UV.LocalNormalShear
import UV.LocalNormalHeatScaling

/-! Squared Hilbert–Schmidt estimate for every fixed normal configuration with integrable price. The width is sampled at the actual midpoint and both endpoints remain in the cube. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Jet
variable (j : Jet)

def hop (P:Depth) (x:S→ℝ) (z:S × S):ℝ:=
  j.K (coordinates z).2 (P.w (x (coordinates z).1)^2)

theorem hs (B:Region) (P:Depth) {x:S→ℝ} (m:Measurable x)
    (h:Integrable (fun c=>qcost P (x c)) B.μ):
    Integrable (fun p=>j.hop P x p^2) (B.μ.prod B.μ) ∧
    (∫ p,j.hop P x p^2 ∂B.μ.prod B.μ)≤j.sqScale P*∫ c,qcost P (x c) ∂B.μ:=by
  let f:=fun y:S × S=>j.K y.2 (P.w (x y.1)^2)^2
  have a:Measurable f:=(j.measurable_K measurable_snd (by unfold Depth.w;fun_prop)).pow_const _
  have g (y:S × S):0≤f y:=sq_nonneg _
  have k (c:S):(∫ z,f (c,z))≤j.sqScale P*qcost P (x c):=j.sqScale_le P (x c)
  have l:Integrable (fun c=>∫ z,f (c,z)) B.μ:=by
    refine (h.const_mul (j.sqScale P)).mono' (a.stronglyMeasurable.integral_prod_right' (ν:=volume)).aestronglyMeasurable ?_
    filter_upwards with c
    rw [Real.norm_of_nonneg (integral_nonneg (fun z=>g (c,z)))]
    exact k c
  have e:Integrable f (B.μ.prod volume):=by
    refine (integrable_prod_iff (μ:=B.μ) (ν:=volume) (f:=f) a.aestronglyMeasurable).mpr
      ⟨?_,?_⟩
    · filter_upwards with c
      dsimp only [f]
      exact j.squared (P.w_pos (x c))
    simp only [Real.norm_of_nonneg (g _)];exact l
  obtain ⟨u,v⟩:=B.compress a g e
  rw [integral_prod _ e] at v
  change Integrable (f ∘ coordinates) (B.μ.prod B.μ) ∧ (∫ p,f (coordinates p) ∂B.μ.prod B.μ)≤_
  refine ⟨u,v.trans ?_⟩
  rw [←integral_const_mul]
  exact integral_mono l (h.const_mul (j.sqScale P)) k

end Jet
end UV.LocalNormal
