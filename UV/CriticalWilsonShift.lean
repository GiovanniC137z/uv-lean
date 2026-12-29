import UV.CriticalWilsonSource

/-! A translation of the input endpoint acts by the exact reciprocal character on each incoming column. The Wilson chord starts at the original output point. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
open UV.ChargeGrowth
variable {D:ChordFrame} {m:ℝ} (hm:0<m)
open UV.FurtherCurvatureShell
variable (p:Point D) (e:ℝ) (u:V)

open private unfold_wave phase_entry_integrable from UV.RelativeChordLiftedColumn
open private wave_add from UV.RelativeChordFourierCell

def shiftScalar (i j:Fin 4) : SlabKernel.Bounded V where
  val x y:=endpointSpin D.basis p.σ e p.F.A x (y+u) (i,j)
  measurable:=(endpoint_entry_measurable D.basis p.hs e p.F.ha i j).comp (f:=fun a:V×V=>(a.1,a.2+u))
    (measurable_fst.prodMk (measurable_snd.add_const u))
  bound:=(endpoint_entry_bound D.basis p.hs).choose
  nonneg:=(endpoint_entry_bound D.basis p.hs).choose_spec.1
  bounded x y:=(endpoint_entry_bound D.basis p.hs).choose_spec.2 e p.F.A x (y+u) i j

theorem shift_unfold (i j:Fin 4) (k:TorusMode) (x:V):
    (∫ y,(shiftScalar p e u i j).val x y * normalizedWave D.basis (D.mom k) y
       ∂cellVolume D.basis) =
    phase (D.mom k) (-u) * (normalizedWave D.basis (D.mom k) x *
        ∫ z,phase (D.mom k) z*liftedEntry p.σ e p.F.A x z i j):=by
  have h (y:V):(shiftScalar p e u i j).val x y=∑' w:NormalReciprocalLattice D.basis,
      liftedEntry p.σ e p.F.A x ((w:V)+(y-(x-u))) i j:=by
    simp only [shiftScalar,entry_sum D.basis p.hs,show y+u-x=y-(x-u) by abel]
  simp_rw [h,mul_comm _ (normalizedWave D.basis (D.mom k) _)]
  rw [unfold_wave D (x-u) k _ (phase_entry_integrable p.hs e p.F.ha x _ i j),
    normalizedWave,sub_eq_add_neg,wave_add,normalizedWave]
  ring

theorem shift_read (i j:Fin 4) (k:TorusMode) :
    SlabKernel.operator (cellVolume D.basis) (shiftScalar p e u i j) (cellBasis D k)=
      phase (D.mom k) (-u) • scalarHop D p.hs e p.F.ha i j (cellBasis D k):=by
  apply Lp.ext
  filter_upwards [SlabKernel.operator_coe _ (shiftScalar p e u i j) (cellBasis D k),
    Lp.coeFn_smul (phase (D.mom k) (-u)) (scalarHop D p.hs e p.F.ha i j (cellBasis D k)),
    column_read D p.hs e p.F.ha i j k] with x hx ht hw
  rw [hx,ht,Pi.smul_apply,smul_eq_mul,hw,←shift_unfold p e u i j k x]
  apply integral_congr_ae
  rw [basis_vector]
  filter_upwards [cellMode_coe D.basis (D.mom k)] with y hy
  rw [incoming,hy]


end UV.CriticalWilson
