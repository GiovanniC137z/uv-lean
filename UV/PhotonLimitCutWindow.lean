import UV.PhotonLimitCutPhase

/-! Move a centered interval into a larger slab. Extend a vector by zero outside its own interval. The restriction has an exact bounded right inverse. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment UV.SectorPlane
open AllStrength Magnetic SlabKernel
open scoped ComplexInnerProductSpace
variable {X:Type} [MeasurableSpace X] {μ ν:Measure X}


structure Window (μ ν:Measure X) where
  shift:X ≃ᵐ X
  active:Set X
  ma:MeasurableSet active
  law:MeasurePreserving shift μ (ν.restrict active)

namespace Window
variable (W:Window μ ν)

theorem le:μ.map W.shift≤ν:=W.law.map_eq.trans_le Measure.restrict_le_self

theorem back:MeasurePreserving W.shift.symm (ν.restrict W.active) μ:=by
  refine ⟨W.shift.symm.measurable,?_⟩
  rw [←W.law.map_eq,Measure.map_map W.shift.symm.measurable W.shift.measurable,
    W.shift.symm_comp_self,Measure.map_id]

def ext (v:Lp ℂ 2 μ):X→ℂ:=W.active.indicator (v ∘ W.shift.symm)

theorem ext_mem (v:Lp ℂ 2 μ):MemLp (W.ext v) 2 ν:=
  (memLp_indicator_iff_restrict W.ma).mpr ((Lp.memLp v).comp_measurePreserving W.back)

theorem ext_norm (v:Lp ℂ 2 μ):‖(W.ext_mem v).toLp _‖=‖v‖:=by
  rw [Lp.norm_toLp,Lp.norm_def,ext,eLpNorm_indicator_eq_eLpNorm_restrict W.ma,
    ←eLpNorm_map_measure (Lp.stronglyMeasurable v).aestronglyMeasurable W.shift.symm.measurable.aemeasurable,
    W.back.map_eq]

theorem ext_ae {f g h:X→ℂ} (d:∀ᵐ u ∂μ,f u=g u+h u):
    ∀ᵐ x ∂ν,W.active.indicator (f ∘ W.shift.symm) x=
      W.active.indicator (g ∘ W.shift.symm) x+W.active.indicator (h ∘ W.shift.symm) x:=by
  filter_upwards [(ae_restrict_iff' W.ma).mp (W.back.quasiMeasurePreserving.ae d)] with x a
  by_cases k:x∈W.active
  · simp only [indicator_of_mem k,Function.comp_apply,a k]
  simp [k]

def pad:Lp ℂ 2 μ→L[ℂ]Lp ℂ 2 ν:=
  LinearMap.mkContinuous
    { toFun:=fun v=>(W.ext_mem v).toLp _
      map_add':=by
        intro v w
        let q:=fun u=>(W.ext_mem u).toLp _
        apply Lp.ext
        filter_upwards [(W.ext_mem (v+w)).coeFn_toLp,(W.ext_mem v).coeFn_toLp,
          (W.ext_mem w).coeFn_toLp,Lp.coeFn_add (q v) (q w),W.ext_ae (Lp.coeFn_add v w)]
          with x a b c d e
        exact a.trans (e.trans ((congrArg₂ (·+·) b.symm c.symm).trans d.symm))
      map_smul':=by
        intro c v
        apply Lp.ext
        filter_upwards [(W.ext_mem (c • v)).coeFn_toLp,(W.ext_mem v).coeFn_toLp,
          Lp.coeFn_smul c ((W.ext_mem v).toLp _),
          (ae_restrict_iff' W.ma).mp (W.back.quasiMeasurePreserving.ae (Lp.coeFn_smul c v))]
          with x a b d e
        rw [a,RingHom.id_apply,d,Pi.smul_apply,b,ext,ext]
        by_cases k:x∈W.active
        · rw [indicator_of_mem k,indicator_of_mem k];exact e k
        simp [k] }
    1 (fun v=>(W.ext_norm v).trans_le (one_mul _).symm.le)

def take:=pull _ W.shift.measurable W.le
theorem take_rep (v:Lp ℂ 2 ν):∀ᵐ x ∂μ,W.take v x=v (W.shift x):=pull_rep ..
theorem left (v:Lp ℂ 2 μ):W.take (W.pad v)=v:=by
  apply Lp.ext
  filter_upwards [W.take_rep (W.pad v),pull_ae _ W.shift.measurable W.le
    (W.ext_mem v).coeFn_toLp,W.law.quasiMeasurePreserving.ae (ae_restrict_mem W.ma)] with x a b c
  rw [a,show W.pad v (W.shift x)=W.ext v (W.shift x) from b,ext,indicator_of_mem c,
    Function.comp_apply,W.shift.symm_apply_apply]

end Window
end UV.PhotonLimit
