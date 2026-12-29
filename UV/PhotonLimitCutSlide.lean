import UV.PhotonLimitCutDet
import UV.ZeroKuboVacDeterminant

/-! Shift from a symmetric slab into an arbitrary subinterval. The time endpoints are immaterial to the measure and the spatial cell keeps its prescribed representatives. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.SectorPlane UV.OpticalMoment UV.SlabPhoton.Vacuum
open UV.SlabPhoton
open Magnetic SlabKernel
open scoped ComplexInnerProductSpace
namespace Sew
variable (M:Model false) (R L d:ℝ)


def span (L d:ℝ):Set ℝ:=Ioo (d-L) (d+L)
def active (L d:ℝ):Set TwoBandPoint:=span L d ×ˢ univ

theorem shift_law (h:0≤d-L) (b:d+L≤M.T):
    MeasurePreserving (Prod.map (fun t:ℝ=>t+d) (id:Spatial→Spatial))
      (Vacuum.slab L R) ((M.spaceTime (box R)).restrict (active L d)):=by
  have z:(fun t:ℝ=>t+d) ⁻¹' span L d=Ioo (-L) L:=by
    ext x
    simp only [mem_preimage,span,mem_Ioo]
    constructor <;> intro u <;> constructor <;> linarith
  have y:span L d⊆Ioc 0 M.T:=by
    intro t a
    exact ⟨h.trans_lt a.1,a.2.le.trans b⟩
  have a:MeasurePreserving (fun t:ℝ=>t+d) ((volume:Measure ℝ).restrict (Icc (-L) L))
      (M.slab.restrict (span L d)):=by
    rw [Model.slab,Measure.restrict_restrict_of_subset y,←Measure.restrict_congr_set Ioo_ae_eq_Icc,
      ←z]
    exact (measurePreserving_add_right volume d).restrict_preimage measurableSet_Ioo
  rw [slab_prod,Model.spaceTime,active,←Measure.prod_restrict,Measure.restrict_univ]
  exact a.prod (MeasurePreserving.id _)

def slide (h:0≤d-L) (b:d+L≤M.T):
    Window (Vacuum.slab L R) (M.spaceTime (box R)) where
  shift:=(MeasurableEquiv.addRight d).prodCongr (MeasurableEquiv.refl _)
  active:=active L d
  ma:=measurableSet_Ioo.prod MeasurableSet.univ
  law:=shift_law M R L d h b

theorem in_time:∀ᵐ x ∂Vacuum.slab L R,x.1∈Ioo (-L) L:=by
  rw [slab_prod,←Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
theorem in_space:∀ᵐ x ∂Vacuum.slab L R,x.2∈cube R:=by
  rw [slab_prod]
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (twoBand_torus_cell_measurable ..))
theorem distinct (t:ℝ):∀ᵐ x ∂Vacuum.slab L R,x.1≠t:=by
  rw [slab_prod]
  exact Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_of_ae (show ∀ᵐ x:ℝ,x≠t from by
      simp [ae_iff]))

end Sew
end UV.PhotonLimit
