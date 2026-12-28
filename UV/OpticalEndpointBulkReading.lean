import UV.OpticalEndpointReadings

/-! The two independent normal profile readouts contract to the free bulk covariance. The charged derivative factors remain on the Wilson arrows. -/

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
open UV.OpticalBulk

def sampledBulk (H : NormalPacket) (p : M.Path) (t : ℝ) (z : Beam) :=
  (sineReadout H.h (M.aperture p t) z.2:ℂ)*M.spaceEnd p t z.1

theorem paired_bulk (H K : NormalPacket) (p : M.Path) {s t : ℝ}
    (hs : s∈Icc 0 M.T) (ht : t∈Icc 0 M.T) (z : Beam) :
    M.wideRead false p s z (.bulk H)*M.wideRead true p t z (.bulk K)=
      M.sampledBulk H p s z*conj (M.sampledBulk K p t z)*(M.bulkLine z:ℂ) := by
  have a : M.aperture p s>0:=M.width_pos (p.property s hs)
  have b : M.aperture p t>0:=M.width_pos (p.property t ht)
  change (M.attenuate z:ℂ)*((H.read (M.aperture p s) z.2:ℂ)*M.oriented false p s z.1 .space)*
    ((M.attenuate z:ℂ)*((K.read (M.aperture p t) z.2:ℂ)*M.oriented true p t z.1 .space))=_
  rw [H.read_exact a,K.read_exact b,mul_mul_mul_comm,
    mul_mul_mul_comm (sineReadout _ _ _:ℂ),M.transverse_pair,
    sampledBulk,sampledBulk,map_mul,Complex.conj_ofReal,←(M.attenuate_band z).2.2]
  push_cast
  ring

theorem bright_atom (e : Bool) (H : NormalPacket) (p : M.Path) (t : ℝ) (z : Photon) :
    M.wideRead e p t (z,0) (.bulk H)=0 := by
  simp only [wideRead,vertical,H.read_zero,Complex.ofReal_zero,zero_mul,mul_zero]

theorem mixed_zero (e f : Bool) (p : M.Path) (s t : ℝ) (z : Beam) (H : NormalPacket)
    (d : Tip) (h : ∀ K,d≠.bulk K) :
    M.wideRead e p s z (.bulk H)*M.wideRead f p t z d=0 := by
  rcases z with ⟨z,η⟩
  by_cases b : η=0
  · subst η
    rw [M.bright_atom,zero_mul]
  have a : vertical (M.aperture p t) η d=0 := by
    cases d with
    | bulk K=>exact (h K rfl).elim
    | _=>exact if_neg b
  simp only [wideRead,a,Complex.ofReal_zero,zero_mul,mul_zero]

end Model

end UV.OpticalMoment
