import UV.PhotonLimitModal

/-! The actual signed Fourier sum of the bare test, without a readout or auxiliary smoothing on the measured field. The zero lattice mode is absent at every volume. -/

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
set_option synthInstance.maxHeartbeats 130000

open Family Mesh
variable (S:Cell) (f:Profile) (v:Spatial)

def periodize:Input:=∫ x,restore f x • S.sample (point v x)
def coefficient (k:Mode):Input:=(unitMass S.R/2) • S.modeRead k v f

theorem reweight (k:Mode):
    (∫ x:Event,restore f x • S.signal x.2 v x.1 k)=S.coefficient f v k:=by
  simp only [signal,smul_comm (restore f _) (S.factor k),integral_smul]
  change S.factor k • S.modeRead k v (restore f)=_
  rw [factor,show unitMass S.R*smooth (p S.R k)/2=unitMass S.R/2*smooth (p S.R k) by ring,
    mul_smul,mode_exact];rfl

theorem periodize_sum:HasSum (S.coefficient f v) (S.periodize f v):=by
  let M:=‖v‖*√S.R
  let r (k:Mode) (x:Event):=restore f x • S.signal x.2 v x.1 k
  have b:Summable (fun k=>S.factor k*M):=S.factor_sum.mul_right M
  have e:S.coefficient f v=fun k=>∫ x,r k x:=funext fun k=>(S.reweight f v k).symm
  rw [e,periodize]
  apply hasSum_integral_of_dominated_convergence (F:=r) (fun k x=>‖restore f x‖*(S.factor k*M))
  · intro k
    exact ((restore f).continuous.smul (continuous_const.smul (S.plane_ct k v))).aestronglyMeasurable
  · intro k
    filter_upwards with x
    change ‖restore f x • S.factor k • S.plane k v x‖≤_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (S.factor_pos k).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (S.plane_size k v x) (S.factor_pos k).le) (norm_nonneg _)
  · exact ae_of_all _ fun x=>b.mul_left ‖restore f x‖
  · simp_rw [tsum_mul_left]
    exact (restore f).integrable.norm.mul_const _
  filter_upwards with x
  exact (S.signal_sum x.2 v x.1).hasSum.const_smul (restore f x)


end Cell
end UV.PhotonLimit
