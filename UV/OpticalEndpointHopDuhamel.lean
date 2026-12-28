import UV.OpticalEndpointHopKernels
import UV.OpticalEndpointHopMasks

/-! The retarded and advanced slots use opposite one-sided time orderings. At a coincident endpoint the free slot is taken from the same side as the exact Green kernel. -/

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
variable (M : Model false)
open Hopping
open Flow
variable {V:ℝ→ℂ}

abbrev Column := Bool→ℝ→ℂ

def extend (V:ℝ→ℂ) (H:Column) (i:Bool) (t:ℝ) :=
  ∫ r,M.bareSlot i t r*flipEntry i (V r)*H (!i) r ∂M.slab

def exactColumn (V:ℝ→ℂ) (j:Bool) (s:ℝ) : Column :=
  fun i t=>Flow.green M.m M.T V i j t s

def direct (j:Bool) (s:ℝ) (i:Bool) (t:ℝ) :=
  if i=j then (if i=false ∧ s=t then 1 else M.bareSlot i t s) else 0

theorem extend_left (V:ℝ→ℂ) (j:Bool) {t:ℝ} (h:t∈Icc 0 M.T) (s:ℝ) :
    M.extend V (M.exactColumn V j s) false t =
      ∫ r in (0:ℝ)..t,feed M.m M.T V false j t s r := by
  rw [extend,intervalIntegral.integral_of_le h.1,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have u:(volume:Measure ℝ).restrict (Ioo 0 t)=M.slab.restrict (Ioo 0 t) := by
    rw [slab,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr
      (show Ioo 0 t⊆Ioc 0 M.T from fun _ v=>⟨v.1,v.2.le.trans h.2⟩)]
  rw [u,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  by_cases a:r<t
  · rw [indicator_of_mem (show r∈Ioo 0 t from ⟨hr.1,a⟩)]
    simp [bareSlot_explicit,a,feed,Flow.decay,Flow.rate,Flow.link,flipEntry,exactColumn,mul_assoc]
  rw [indicator_of_notMem (show r∉Ioo 0 t from fun v=>a v.2)]
  simp [bareSlot_explicit,a]

theorem extend_right (V:ℝ→ℂ) (j:Bool) {t:ℝ} (h:t∈Icc 0 M.T) (s:ℝ) :
    M.extend V (M.exactColumn V j s) true t =
      -(∫ r in t..M.T,feed M.m M.T V true j t s r) := by
  rw [extend,intervalIntegral.integral_of_le h.2]
  have u:(volume:Measure ℝ).restrict (Ioc t M.T)=M.slab.restrict (Ioc t M.T) := by
    rw [slab,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr
      (show Ioc t M.T⊆Ioc 0 M.T from fun _ v=>⟨h.1.trans_lt v.1,v.2⟩)]
  rw [u,←integral_indicator (s:=Ioc t M.T) measurableSet_Ioc,←integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  by_cases a:t<r
  · rw [indicator_of_mem (show r∈Ioc t M.T from ⟨a,hr.2⟩)]
    simp [bareSlot_explicit,a,feed,Flow.decay,Flow.rate,Flow.link,flipEntry,exactColumn,mul_assoc]
  rw [indicator_of_notMem (show r∉Ioc t M.T from fun v=>a v.1)]
  simp [bareSlot_explicit,a]

end Model

end UV.OpticalMoment
