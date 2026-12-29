import UV.CriticalWilsonMesh
import UV.CriticalWilsonPeak

/-! Uniform grid maxima for both kinds of Maxwell observation at every smoothing depth. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical

variable (C:ℝ) (L:ℕ) (hC:1≤C)
def pop (C:ℝ):=(2*C+5)^4
def order (L:ℕ):=(12+L)*4

include hr r1 hC in
theorem grid_card: (Fintype.card (Grid C L r):ℝ)≤pop C/r^(order L):=by
  rw [Fintype.card_coe,modeBox_card]
  unfold order pop
  push_cast
  rw [pow_mul,←div_pow]
  apply pow_le_pow_left₀ (by positivity)
  have t:(width C L r:ℝ)≤(C+1)/r^(12+L)+1:=by
    have hc:0<C:=by linarith
    exact (Nat.ceil_lt_add_one (by positivity)).le
  rw [le_div_iff₀ (by positivity)]
  rw [←sub_le_iff_le_add,le_div_iff₀ (by positivity)] at t
  linarith only [t,pow_le_one₀ hr.le r1 (n:=12+L)]

abbrev FieldIndex (C:ℝ) (L:ℕ) (r:ℝ):= Grid C L r × Fin 4
abbrev BendIndex (C:ℝ) (L:ℕ) (r:ℝ):=FieldIndex C L r × FieldIndex C L r

variable (s:ℝ) (ε:ℝ) (hε:0<ε)
def levels (r:ℝ) (i:FieldIndex C L r) (X:Sample) :=
  r * field D s r X (site C L i.1) i.2
def bends (r σ:ℝ) (i:BendIndex C L r) (X:Sample) :=
  let z:=site C L i.2.1
  (‖z‖/gauge r σ z)*bend (field D s r X) (site C L i.1.1) z (osAxis i.1.2) i.2.2

def fieldBill:=peakCost ε (pop C*4) (fieldCost D s) (order L)
def bendBill:=peakCost ε ((pop C*4)^2) (chordCost D s) (order L*2)

include hr r1 hC in
theorem field_card: (Fintype.card (FieldIndex C L r):ℝ)≤pop C*4/r^(order L):=by
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (grid_card hr r1 C L hC) (by norm_num:(0:ℝ)≤4)).trans_eq (by ring)

include hr r1 hC hε in
theorem field_bill:Budget (fieldBill D C L s ε) (peak (levels D C L s r) r ε):=
  peak_budget hr r1 _ hε (field_card hr r1 C L hC) (fun i=>field_normal D hr r1 s i.2 _)

include hr r1 hC hε in
theorem bend_bill {σ:ℝ} (hs:0<σ) (hσ:σ≤1):
    Budget (bendBill D C L s ε) (peak (bends D C L s r σ) r ε):=by
  refine peak_budget hr r1 _ hε ?_ (fun i=>chord_normal D hr r1 s i.2.2 _ _ _ hs hσ)
  rw [Fintype.card_prod,Nat.cast_mul,←sq,pow_mul,←div_pow]
  exact pow_le_pow_left₀ (by positivity) (field_card hr r1 C L hC) _


end UV.CriticalWilson
