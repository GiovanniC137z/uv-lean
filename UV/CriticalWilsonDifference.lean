import UV.CriticalWilsonShift

/-! Four-spinor difference kernels. A single translation controls the full weighted column sum, including all windings. -/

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

open SlabKernel

def shiftFull : Bounded SpinPoint where
  val x y:=(fullKernel D.basis p.hs e p.F.ha).val x (y.1+u,y.2)
  measurable:=(fullKernel D.basis p.hs e p.F.ha).measurable.comp (f:=fun a:SpinPoint×SpinPoint=>(a.1,a.2.1+u,a.2.2))
    (measurable_fst.prodMk ((measurable_snd.fst.add_const u).prodMk measurable_snd.snd))
  bound:=(fullKernel D.basis p.hs e p.F.ha).bound
  nonneg:=(fullKernel D.basis p.hs e p.F.ha).nonneg
  bounded x y:=(fullKernel D.basis p.hs e p.F.ha).bounded x (y.1+u,y.2)

def diff (K L:Bounded SpinPoint) : Bounded SpinPoint where
  val x y:=K.val x y-L.val x y
  measurable:=K.measurable.sub L.measurable
  bound:=K.bound+L.bound
  nonneg:=add_nonneg K.nonneg L.nonneg
  bounded x y:=(norm_sub_le ..).trans (add_le_add (K.bounded x y) (L.bounded x y))

def delta := diff (shiftFull p e u) (fullKernel D.basis p.hs e p.F.ha)

def momentum (D:ChordFrame) (i:Ix):=D.mom (blockOrder i).2

theorem shifted (i j:Ix):
    matrixEntry (table (spinVolume D.basis) (blockBasis D) (shiftFull p e u)) i j =
    phase (momentum D j) (-u) * ⟪blockBasis D i,p.A e (blockBasis D j)⟫:=by
  have h (a b:Fin 4) (k:TorusMode) :
      project D (operator (fiberLaw D 4) (shiftFull p e u) (injectSpin D b (cellBasis D k))) a=
      operator (cellVolume D.basis) (shiftScalar p e u a b) (cellBasis D k):=by
    simpa only [one_smul] using component D (shiftFull p e u) (shiftScalar p e u a b)
      a b 1 (fun x y=> (one_mul _).symm) (cellBasis D k)
  rw [table_entry]
  change ⟪blockBasis D i,operator (fiberLaw D 4) (shiftFull p e u) (blockBasis D j)⟫=_
  rw [block_vector,block_vector,spinVector,spinVector,inject_inner,h,shift_read,
    inner_smul_right,inject_inner,Point.A,full_component]
  rfl

def deltaTable (m:ℝ):HSKernel Ix:=
  (m:ℂ)⁻¹ • table (spinVolume D.basis) (blockBasis D) (delta p e u)

theorem delta_read (i j:Ix):
    matrixEntry (deltaTable p e u m) i j =
    (phase (momentum D j) (-u)-1)*matrixEntry (hop D p.hs p.F m 0 e).2 i j:=by
  let L:=fullKernel D.basis p.hs e p.F.ha
  let b:=blockBasis D
  have hr:=table_difference (spinVolume D.basis) b (delta p e u) (shiftFull p e u) L L 0
    (fun x y=>by rw [zero_smul,sub_zero];rfl)
  rw [zero_smul,sub_zero] at hr
  rw [deltaTable,hr]
  change (m:ℂ)⁻¹ * (matrixEntry (table (spinVolume D.basis) b (shiftFull p e u)) i j -
    matrixEntry (table (spinVolume D.basis) b L) i j)=_
  unfold b
  rw [shifted,table_entry,hop,table_read,inner_smul_right]
  unfold Point.A fullHop L
  ring_nf
  rfl


end UV.CriticalWilson
