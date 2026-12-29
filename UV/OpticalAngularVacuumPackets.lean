import UV.OpticalAngularVacuumResults
import UV.OpticalEndpointSectors

/-! For each calibrated conserved sector, the real-coupling diagonal also works on an arbitrary square-summable radial packet. No nonzero-sector restriction is involved. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
open UV.ContinueCollarHSIdentity

variable (M:Model) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

def massPacket (v:ℤ→RadialL2):=∑' j,‖v j‖^2

theorem all_packets (v:ℕ→ℤ→RadialL2) (a:∀ i,Model.packet (v i))
    (f:Summable (fun i=>massPacket (v i))) (p:∃ i j,v i j≠0):
    RealDiagonal (M.placed 0) e h (optical 0) (.inl M.E.sub)
      (fun i k=>radialKet (v i k) n) (fun i=>massPacket (v i)):=by
  refine prepared _ _ _ _ _ _ _ (fun i k=>radial_neutral _ _) ?_ f ?_
  · intro i
    simp only [radial_mass]
    exact (a i).hasSum
  obtain ⟨i,j,w⟩:=p
  exact ⟨i,(a i).tsum_pos (fun _=>sq_nonneg _) j (pow_pos (norm_pos_iff.mpr w) 2)⟩

theorem one_packet {v:ℤ→RadialL2} (a:Model.packet v) (b:v≠0):
    let F:=optical 0
    let w:=fun (_:ℕ) j=>radialKet (v j) n
    let z:=fun j=>matrix (M.placed 0) e h F (.inl M.E.sub) w (0,j)
    Summable (fun j=>‖z j‖) ∧ ∃ t:ℝ,HasSum z (t:ℂ) ∧ 0<t ∧
      t≤exp (M.T*shift (M.placed 0) e h 0 (.inl M.E.sub))*massPacket v:=by
  intro F w z
  let R:=realizationAt (M.placed 0) e h F (.inl M.E.sub)
  let B:=shift (M.placed 0) e h 0 (.inl M.E.sub)
  let d:=fun j=>FlightVacuum.diagonal (R j) B M.T (radialKet (v j) n)
  have y (j:ℤ):z j=(d j:ℂ):=by
    change ⟪radialKet (v j) n,evolve (R j) B M.T (radialKet (v j) n)⟫=_
    unfold d
    rw [FlightVacuum.diagonal,time_square _ _ M.ht.le,Complex.ofReal_re]
  have u (j:ℤ):0≤d j:=diagonal_nn (R j) B M.ht.le _
  have g (j:ℤ):d j≤exp (M.T*B)*‖v j‖^2:=by
    rw [←radial_mass (v j) n]
    exact diagonal_upper (R j) B M.ht.le _
  have c:=(show Summable (fun j=>‖v j‖^2) from a).hasSum.mul_left (exp (M.T*B))
  have k:Summable d:=c.summable.of_nonneg_of_le u g
  refine ⟨k.congr (fun j=>?_),∑' j,d j,(Complex.ofRealCLM.hasSum k.hasSum).congr_fun y,?_,
    (k.tsum_le_tsum g c.summable).trans_eq c.tsum_eq⟩
  · rw [y,Complex.norm_real,Real.norm_of_nonneg (u j)]
  obtain ⟨j,f⟩:=Function.ne_iff.mp b
  have t:radialKet (v j) n≠0:=by
    intro m
    have l:=radial_mass (v j) n
    rw [m,norm_zero,zero_pow (by decide:2≠0)] at l
    exact f (norm_eq_zero.mp (sq_eq_zero_iff.mp l.symm))
  exact k.tsum_pos u j (diagonal_strict (R j) B
    (block_trial (M.placed 0) e h F.gap F.offset F.jump (F.index j) (.inl M.E.sub)
      (F.separates j)) M.ht.le t)

end UV.WilsonForm.AngularVacuum
