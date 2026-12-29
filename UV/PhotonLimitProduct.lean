import UV.PhotonLimitIntegrate

/-! A free or interacting covariance may be tested in both variables at once. Fubini follows from the product of the two integrable norms. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)


set_option synthInstance.maxHeartbeats 120000
abbrev PairSpace:=Event×Event
def weight (f g:Profile) (z:PairSpace):=f z.1*g z.2

theorem weight_int (f g:Profile):Integrable (weight f g):=
  (f.integrable (μ:=volume)).mul_prod (g.integrable (μ:=volume))
theorem weight_ct (f g:Profile):Continuous (weight f g):=
  (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)

section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f g:Profile) {u v:Event→E}
theorem product_pair (c:Continuous u) (r:Continuous v)
    (i:Integrable (fun x=>f x • u x)) (j:Integrable (fun x=>g x • v x)):
    ⟪∫ x,f x • u x,∫ x,g x • v x⟫=∫ z:PairSpace,weight f g z*⟪u z.1,v z.2⟫:=by
  let a:Event→E:=fun x=>f x • u x
  let b:Event→E:=fun x=>g x • v x
  have ca:Continuous a:=f.continuous.smul c
  have cb:Continuous b:=g.continuous.smul r
  have h:Integrable (fun z:PairSpace=>⟪a z.1,b z.2⟫) (volume.prod volume):=by
    refine (i.norm.mul_prod j.norm).mono' ((ca.comp continuous_fst).inner (𝕜:=ℝ)
      (cb.comp continuous_snd)).aestronglyMeasurable ?_
    filter_upwards with z
    exact norm_inner_le_norm ..
  calc
    _ = ∫ z:PairSpace,⟪a z.1,b z.2⟫ ∂volume.prod volume:=by
      rw [integral_prod _ h,real_inner_comm,←integral_inner i]
      apply integral_congr_ae
      filter_upwards with x
      exact (real_inner_comm ..).trans (integral_inner j _).symm
    _ = _:=by
      rw [Measure.volume_eq_prod Event Event]
      apply integral_congr_ae
      filter_upwards with z
      simp only [a,b,weight,real_inner_smul_left,real_inner_smul_right,mul_assoc]
      ring
end

end Family
end Cell
end UV.PhotonLimit
