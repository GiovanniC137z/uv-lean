import UV.OpticalEndpointOrderedVariance
import UV.OpticalEndpointOrderedMarks
import UV.OpticalEndpointOrderedExponential

/-! The same Maxwell characteristic function in photon variables. Its temporal channel is the Coulomb quadratic form at each spatial mode after the frequency integral. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabOrder UV.SlabPhoton
variable {ι:Type} (s:Finset ι) (p:M.Path) (a:ι→Address) (n:ι→LiftIndex) (c:ι→ℝ)
def intensity (z:Photon) := M.waveUnit^2 * ∑ d:Fin 4,‖M.collectedMode s p a n c z d‖^2

theorem mode_variance (hp:M.inside p) :
    Integrable (M.intensity s p a n c) photonLaw ∧
    ‖M.superpose s p a n c‖^2=∫ z,M.intensity s p a n c z ∂photonLaw := by
  obtain ⟨i,e⟩:=M.quadrature_cost s p a n c hp
  change Integrable _ ((Measure.count:Measure (Bool × Fin 4)).prod photonLaw) at i
  rw [integral_prod_symm _ i] at e
  have d:(fun z:Photon=>∫ j:Bool × Fin 4,M.quadrature s p a n c (j,z)^2 ∂Measure.count)
      =ᵐ[photonLaw] M.intensity s p a n c:=by
    filter_upwards [i.prod_left_ae] with z iz
    rw [integral_fintype _ iz,Fintype.sum_prod_type,Finset.sum_comm,intensity,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    let u:=M.collectedMode s p a n c z j
    have h:=splitReal_dot u u
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re] at h
    simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul,quadrature,
      mul_pow,←Finset.mul_sum]
    exact congrArg (M.waveUnit^2 * ·) (by simpa only [sq] using h)
  exact ⟨i.integral_prod_right.congr d,e.symm.trans (integral_congr_ae d)⟩

theorem temporal_intensity (k:Site) :
    (∫ ν:ℝ,M.waveUnit^2*‖M.collectedMode s p a n c (k,ν) 0‖^2)=
      (∫ t,‖M.chargeHistory s p k a c t‖^2 ∂M.slab)/M.cellSize := by
  simp_rw [M.collectedMode_zero]
  rw [integral_const_mul,(M.configuration_parseval s p k a n c).2]
  have f:=M.cellSize_pos
  rw [waveUnit,show 2*π*M.period 0*M.period 1*M.period 2=2*π*M.cellSize by
    unfold cellSize;ring,inv_pow,sq_sqrt (by positivity)]
  field_simp

theorem field_average (hp:M.inside p) {I:Type} [Countable I] (b:HilbertBasis I ℝ NoiseSpace) (e:ℝ) :
    (∫ ξ,UV.SlabPhoton.Vacuum.character (e*(∑ j∈s,c j*(M.gauge b (p,ξ)).dose (a j) (n j))) ∂white I)=
      Complex.exp ((-(e^2*(∫ z,M.intensity s p a n c z ∂photonLaw))/2:ℝ):ℂ) := by
  rw [M.gauge_character,(M.mode_variance s p a n c hp).2]

end Model

end UV.OpticalMoment
