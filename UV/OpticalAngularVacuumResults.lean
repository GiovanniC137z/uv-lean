import UV.OpticalAngularVacuumFamily
import UV.OpticalEndpointShiftResult
import UV.OpticalEndpointCircleConnected

/-! Three angular representations. The positive lower gap is used in the ordinary moving-depth estimates. Only the exponent condition is used for optical shifts through zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum

def nonzero:Family Gap.Sector:=⟨1,0,0,Subtype.val,fixed_gap⟩
def orbit (D:BundleGap):Family D.Sector:=⟨D.lower,D.offset,D.jump,Subtype.val,orbit_gap D⟩
def optical (l:ℤ):Family ℤ:=⟨0,0,l,id,through_zero l⟩

theorem has_mass {X:Type} [NormedAddCommGroup X] {v:ℕ→X} (a:∃ i,v i≠0):
    ∃ i,0<‖v i‖^2:=by
  obtain ⟨i,p⟩:=a
  exact ⟨i,pow_pos (norm_pos_iff.mpr p) _⟩

variable (M:Model false) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

theorem bfv (d:Gap.Trace):
    RealDiagonal M.unscaled e h nonzero (.inr zero_lt_one)
      (fun i k=>radialKet (d.col i k) n) (fun i=>‖d.col i‖^2):=by
  refine prepared _ _ _ _ _ _ _ (fun i k=>radial_neutral _ _) ?_ d.hs (has_mass d.live)
  intro i
  simp only [radial_mass]
  exact Gap.vector_sq _

theorem shifted_orbits (D:BundleGap) (d:D.Trace):
    RealDiagonal M.unscaled e h (orbit D) (.inr D.pos)
      (fun i k=>radialKet (d.col i k) n) (fun i=>‖d.col i‖^2):=by
  refine prepared _ _ _ _ _ _ _ (fun i k=>radial_neutral _ _) ?_ d.hs (has_mass d.live)
  intro i
  simp only [radial_mass]
  exact D.vector_sq _

theorem optical_all (K:Model) (l:ℤ) (p:Preparation):
    RealDiagonal (K.placed 0) e h (optical l) (.inl K.E.sub)
      (fun i j=>ket (p.v i) n j) (fun i=>‖p.v i‖^2):=
  prepared _ _ _ _ _ _ _ (fun i j=>angular_neutral_ket n (p.v i) j)
    (fun i=>all_angular (p.v i) n) p.trace (has_mass p.nz)

end UV.WilsonForm.AngularVacuum
