import UV.RelativisticFlightVacuumInvariant
import UV.RelativisticFlightSeaResult
import UV.OpticalEndpointArbitrarySpinMode

/-! Compress the actual spin corner to the active modes. These real-linear entries are valid heat channels for the finite-order graph construction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open UV.FixedShell UV.OpticalMoment.AllStrength UV.OpticalMoment.Clifford
open UV.NeutralTipPair SlabKernel
variable (M:OpticalMoment.Model) {n:ℕ} (u:SpinFrame n)

def cornerRead (a b:Slot):Spatial→L[ℝ]ℂ where
  toFun x:=corner x a b
  map_add' x y:=by
    have k:=map_add alphaMap x y
    change alpha (x+y)=alpha x+alpha y at k
    rw [corner,corner,corner,k,mul_add,add_mul,Matrix.add_apply]
  map_smul' r x:=by
    rw [corner,corner,alpha_mul,mul_smul_comm,smul_mul_assoc,Matrix.smul_apply]
    simp
  cont:=corner_ct a b

def compress (L:Slot→Slot→ℂ) (i j:Fin n):ℂ:=
  ∑ a,(∑ b,L a b*u j b)*conj (u i a)

def folded {X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L:Slot→Slot→X→L[ℝ]ℂ) (i j:Fin n):X→L[ℝ]ℂ:=
  ∑ a,conj (u i a) • (∑ b,u j b • L a b)

theorem folded_eval {X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L:Slot→Slot→X→L[ℝ]ℂ) (i j:Fin n) (x:X):
    folded u L i j x=compress u (fun a b=>L a b x) i j:=by
  simp only [folded,compress,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [mul_comm]
  exact congrArg (·*_) (Finset.sum_congr rfl fun b _=>mul_comm _ _)

def bitRead (a b:Slot):ℝ→L[ℝ]ℂ:=scalarBit a b • Complex.ofRealCLM

def channel (i j:Fin n):M.HeatChannel:=
  if h:M.E.b=0 then .scalar h (folded u bitRead i j)
  else .spin (M.E.slots.resolve_left h) (folded u cornerRead i j)

def bare {cal:Bool} (M:OpticalMoment.Model cal) (r:ℝ) (x:Spatial) (a b:Slot):ℂ:=
  if M.E.b=0 then scalarBit a b*(M.symbol r x:ℂ) else corner (M.zoomSymbol M.spinSeed r x) a b

theorem compressed (r:ℝ) (x:Spatial) (i j:Fin n):
    M.originalHop (channel M u) r x i j=compress u (bare M r x) i j:=by
  unfold originalHop channel
  split
  · rename_i h
    simp only [HeatChannel.derivative,mark,iteratedFDeriv_zero_apply,M.zero_symbol h,
      folded_eval,compress,bare,h,if_true]
    rfl
  rename_i h
  simp only [HeatChannel.derivative,mark,iteratedFDeriv_zero_apply,folded_eval,compress,bare,h,if_false]
  rfl

def speciesData (l:ℤ):PairSpecies n:=M.assembled (fun _ _=>l) (channel M u)

theorem admitted_pair (l:ℤ):M.admitsPair (speciesData M u l):=M.original_admitted _ _

end UV.WilsonForm.FlightVacuum
