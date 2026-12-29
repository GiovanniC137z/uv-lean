import UV.PhotonLimitCross

/-! Remove the auxiliary spatial factors on both slots by a symmetry of the product measure. -/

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


theorem cross_swap (k:ℝ→ℝ) (u:Spatial) (f g:Profile):
    cross k u f g=cross (fun t=>k (-t)) u g f:=by
  unfold cross
  rw [Measure.volume_eq_prod Event Event,←integral_prod_swap (integrand k u f g)]
  apply integral_congr_ae
  filter_upwards with z
  have e:cos ⟪u,z.2.2-z.1.2⟫=cos ⟪u,z.1.2-z.2.2⟫:=by
    rw [←neg_sub z.1.2,inner_neg_right,Real.cos_neg]
  simp only [integrand,delay,phase,weight,Prod.fst_swap,Prod.snd_swap,neg_sub,e]
  ring

namespace Envelope
variable (b:Envelope) (u:Spatial) (f g:Profile)
def reverse:Envelope:=⟨fun t=>b.k (-t),b.ct.comp continuous_id.neg,b.bound.imp fun _ h t=>h (-t)⟩
theorem cancel_second:smooth u*cross b.k u f (restore g)=cross b.k u f g:=by
  rw [cross_swap b.k u f (restore g),cross_swap b.k u f g]
  exact b.reverse.cancel_first u g f
theorem cancel_both:smooth u^2*cross b.k u (restore f) (restore g)=cross b.k u f g:=by
  rw [sq,mul_assoc,cancel_first,cancel_second]
end Envelope

end Family
end Cell
end UV.PhotonLimit
