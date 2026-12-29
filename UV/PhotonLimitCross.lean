import UV.PhotonLimitCancel
import UV.PhotonLimitProduct

/-! Time-dependent two-point multipliers tested with one spatial Fourier wave. Cancellations hold in both arguments, even for a non-symmetric time kernel. -/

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


def delay (z:PairSpace):=z.1.1-z.2.1
def phase (u:Spatial) (z:PairSpace):=cos ⟪u,z.1.2-z.2.2⟫
def integrand (k:ℝ→ℝ) (u:Spatial) (f g:Profile) (z:PairSpace):=
  k (delay z)*phase u z*weight f g z
def cross (k:ℝ→ℝ) (u:Spatial) (f g:Profile):=∫ z,integrand k u f g z

namespace Envelope
variable (b:Envelope) (u:Spatial) (f g:Profile)
theorem cross_int:Integrable (integrand b.k u f g):=by
  obtain ⟨M,h⟩:=b.bound
  apply (weight_int f g).bdd_mul
  · have :=b.ct;unfold delay phase;fun_prop
  refine ⟨M,fun z=>?_⟩
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (h _)

def offset (s:ℝ):Envelope:=⟨fun t=>b.k (t-s),b.ct.comp (continuous_id.sub continuous_const),
    b.bound.imp fun _ h t=>h (t-s)⟩

theorem at_one (y:Event):
    (∫ x,integrand b.k u f g (x,y))=(b.offset y.1).listen u (-⟪u,y.2⟫) f*g y:=by
  rw [listen,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  simp only [integrand,delay,phase,weight,tone,offset,inner_add_right,inner_neg_right,sub_eq_add_neg,mul_assoc]

theorem cancel_first:smooth u*cross b.k u (restore f) g=cross b.k u f g:=by
  unfold cross
  rw [Measure.volume_eq_prod Event Event,integral_prod_symm _ (b.cross_int ..),
    integral_prod_symm _ (b.cross_int u f g),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [at_one,at_one,←mul_assoc,cancel]
end Envelope

end Family
end Cell
end UV.PhotonLimit
