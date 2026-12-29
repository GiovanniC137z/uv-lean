import UV.OpticalEndpointInteriorContinuation
import UV.OpticalEndpointInteriorBridge

/-! Two end columns transport the extension result back to individual kernel values at interior radii. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace InteriorHeat

open private UV.OpticalPairVolume.heatColumn UV.OpticalPairVolume.heat_column_coe
  UV.OpticalPairVolume.heat_column_pair UV.OpticalPairVolume.heat_on_column from UV.NeutralTipHeatKernel
open private UV.OpticalPairVolume.heat_kernel_integrable_mul UV.OpticalPairVolume.heat_kernel_real_symm
  UV.OpticalPairVolume.heat_kernel_real_compose from UV.NeutralTipGroundKernel

def column := UV.OpticalPairVolume.heatColumn

theorem column_entry {a b r s : ℝ} (ha : 0<a) (hb : 0<b) (hr : r∈core) (hs : s∈core) :
    ⟪column a r,column b s⟫=neutralFriedrichsKernel (a+b) r s := by
  unfold column
  rw [UV.OpticalPairVolume.heat_column_pair,
    ←neutral_friedrichs_kernel_compose ha hb hr hs]
  apply integral_congr_ae
  filter_upwards [UV.OpticalPairVolume.heat_column_coe b s] with x hx
  rw [hx]

theorem entry_with_gap {a b t r s : ℝ} (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (hr : r∈core) (hs : s∈core) :
    ⟪column a r,neutralFriedrichsHeat t (column b s)⟫=neutralFriedrichsKernel (a+(t+b)) r s := by
  have e : neutralFriedrichsHeat t (column b s)=column (t+b) s :=
    UV.OpticalPairVolume.heat_on_column ht hb hs
  rw [e,column_entry ha (add_pos ht hb) hr hs]

theorem extend_kernel {T r s : ℝ} (hT : 0<T) (hr : r∈core) (hs : s∈core)
    (h : ∀ t : ℝ, 0<t → t≤T → neutralFriedrichsKernel t r s=0) :
    neutralFriedrichsKernel (5/4*T) r s=0 := by
  have a : 0<T/8 := by positivity
  have e : ⟪column (T/8) r,column (T/8) s⟫=0 := by
    rw [column_entry a a hr hs]
    exact h _ (add_pos a a) (by linarith)
  rw [show 5/4*T=T/8+(T+T/8) by ring,←entry_with_gap a a hT hr hs]
  apply extend_element hT _ _ e
  intro t ht he
  rw [entry_with_gap a a ht hr hs]
  exact h _ (by positivity) (by linarith)

end InteriorHeat

end UV.OpticalMoment
