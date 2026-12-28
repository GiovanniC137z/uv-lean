import UV.OpticalEndpointOrderedCharged
import UV.ZeroKuboVacCharacteristic
import UV.ZeroKuboVacCouple

/-! A common Gaussian process for all measured chords and temporal primitives. A Hilbert basis labels independent unit Gaussians. Parseval fixes the covariance. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace SlabOrder

open UV.SlabPhoton UV.SlabPhoton.Vacuum
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {I:Type} (b:HilbertBasis I ℝ H)

def coord (v:H) (i:I) := inner ℝ (b i) v
theorem coord_sq (v:H) : HasSum (fun i=>coord b v i^2) (‖v‖^2) := by
  simpa only [coord,sq,real_inner_comm v (b _),real_inner_self_eq_norm_mul_norm] using
    b.hasSum_inner_mul_inner v v

def fieldVar (v:H) := isonormal (MeasurePreserving.id (white I)) (coord b v)

theorem field_series (v:H) :
    HasSum (summand (MeasurePreserving.id (white I)) (coord b v)) (fieldVar b v) :=
  (summand_summable _ _ (coord_sq b v).summable).hasSum

theorem field_linear (v w:H) (c:ℝ) :
    fieldVar b (c • v+w)=c • fieldVar b v+fieldVar b w := by
  refine (field_series b _).unique (((field_series b v).const_smul c).add
    (field_series b w) |>.congr_fun ?_)
  intro i
  let S:=fun z:H=>summand (MeasurePreserving.id (white I)) (coord b z) i
  have d (z:H):(S z:(I→ℝ)→ℝ) =ᵐ[white I] (fun x=>coord b z i*x i):=MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (c • S v) (S w),Lp.coeFn_smul c (S v),d (c • v+w),d v,d w]
    with x a l t u r
  change S (c • v+w) x=(c • S v+S w) x
  rw [t,a,Pi.add_apply,l,Pi.smul_apply,u,r,coord,inner_add_right,real_inner_smul_right]
  simp only [coord,smul_eq_mul]
  ring

variable [Countable I]

theorem field_character (v:H) (q:ℝ) :
    (∫ x,character (q*fieldVar b v x) ∂white I)=Complex.exp ((-(q^2*‖v‖^2)/2:ℝ):ℂ) := by
  simpa only [fieldVar,(coord_sq b v).tsum_eq] using white_character _ (coord_sq b v).summable q

theorem measure_process {Y:Type} [MeasurableSpace Y] (v:Y→H)
    (m:∀ i,Measurable (fun y=>coord b (v y) i)) :
    ∃ G:Y × (I→ℝ)→ℝ,Measurable G ∧
      ∀ y,(fieldVar b (v y):(I→ℝ)→ℝ)=ᵐ[white I] (fun x=>G (y,x)) := by
  obtain ⟨s,h⟩:=exists_seq_tendsto (atTop:Filter (Finset I))
  apply joint_rep (F:=fun n y=>∑ i∈s n,summand (MeasurePreserving.id (white I)) (coord b (v y)) i)
    (G:=fun y=>fieldVar b (v y)) (f:=fun n z=>cylinder (s n) (coord b (v z.1)) z.2)
  · exact fun n=>Finset.measurable_sum _ fun i _=>
      ((m i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
  · exact fun n y=>partial_ae _ _ _
  · exact fun y=>(field_series b (v y)).comp h

end SlabOrder

end UV.OpticalMoment
