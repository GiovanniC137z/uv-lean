import UV.OpticalEndpointBulkReading
import UV.OpticalEndpointSourceBundle
import UV.OpticalEndpointBulkDomain

/-! The measured Wilson readout is a genuine one-particle vector at each live depth. Its normal covariance is unaffected by the extra boundary magnetic action. -/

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
variable (M : Model)
variable (w : Bool)

theorem physical_boundary (e : Bool) (p : M.Path) (t : ℝ) (z : Photon) (d : Tip)
    (h : ∀ K,d≠.bulk K) :
    M.physicalEnd w e p t (z,0) d=M.boundaryEnd w e p t z d := by
  cases d with
  | bulk K=>exact (h K rfl).elim
  | _=>simp [physicalEnd,lineFactor,wideRead,ratioAt,vertical,wall,boundaryEnd]

theorem physical_bulk (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) (H : NormalPacket) :
    M.physicalEnd w e p t z (.bulk H)=M.wideRead e p t z (.bulk H) := by
  simp [physicalEnd,lineFactor,boundaryPower]

theorem paired_physical (H K : NormalPacket) (p : M.Path) {s t : ℝ}
    (hs : s∈Icc 0 M.T) (ht : t∈Icc 0 M.T) (z : Beam) :
    M.physicalEnd w false p s z (.bulk H)*M.physicalEnd w true p t z (.bulk K)=
      M.sampledBulk H p s z*conj (M.sampledBulk K p t z)*(M.bulkLine z:ℂ) := by
  rw [M.physical_bulk,M.physical_bulk,M.paired_bulk H K p hs ht]

theorem one_particle {p : M.Path} (hp : M.inside p) {t : ℝ} (ht : t∈Icc 0 M.T)
    (e : Bool) (d : Tip) :
    MemLp (fun z=>M.beamEnd e p t z d) 2 beamLaw := by
  have m : Measurable (fun z=>M.beamEnd e p t z d) :=
    M.beam_m (p:=fun _=>p) (t:=fun _=>t) measurable_const measurable_const measurable_id d e
  apply (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
  refine ⟨(m.norm.pow_const (2:ℕ)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_of_nonneg (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  exact (M.beam_cost hp ht d e).trans_lt ENNReal.ofReal_lt_top

theorem vacuum_variance {p : M.Path} (hp : M.inside p) {t : ℝ} (ht : t∈Icc 0 M.T)
    (e : Bool) (H : NormalPacket) :
    MemLp (fun z=>M.physicalEnd w e p t z (.bulk H)) 2
      (photonLaw.prod (volume.restrict (Ioi (0:ℝ)))) := by
  have h:=(M.one_particle hp ht e (.bulk H)).const_mul
    ((M.pulse (p.val t):ℂ)⁻¹)
  have d : (M.pulse (p.val t):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (M.pulse_pos (p.property t ht)).ne'
  rw [←show etaLaw true=volume.restrict (Ioi (0:ℝ)) from rfl,←branch_law]
  simp only [strip_beam,multiplicity,pow_one,inv_mul_cancel_left₀ d] at h
  simp only [M.physical_bulk]
  exact h.mono_measure Measure.restrict_le_self

theorem pure_phase (q X : ℝ) : ‖Complex.exp (Complex.I*((q*X:ℝ):ℂ))‖=1 := by
  rw [Complex.norm_exp]
  simp

end Model

end UV.OpticalMoment
