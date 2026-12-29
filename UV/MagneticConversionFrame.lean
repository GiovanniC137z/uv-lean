import UV.MagneticConversionMotion
import UV.MagneticConversionTerm

/-! The removed total momentum contributes its own plane wave. The free translations act on all remaining particles. Relative momentum is integrated only after the heat factor is retained. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η
variable {α:Type} [MeasurableSpace α] {ν:Measure α} [SFinite ν]
local notation "π₀" => mom.prod ν
namespace Channel
variable (D:Channel ν) (B:Chart μ η) (u:Ratio Λ)


omit [SFinite ν] in
theorem slide_mem (c:S) {f:S×α→X} (m:MemLp f 2 π₀):
    MemLp (fun x=>osc x.1 c • f x) 2 π₀:=by
  exact m.mono ((show Continuous (fun x:S=>osc x c) by unfold osc phase;fun_prop).measurable.comp
    measurable_fst |>.aestronglyMeasurable |>.smul m.1) (.of_forall fun x=>by simp [norm_smul])

def slide (F:Free μ) (c:S) (f:S×α→X) (x:S×α):=osc x.1 c • F.U c (f x)

omit [SFinite ν] in
theorem slide_packet (F:Free μ) (c:S) {f:S×α→X} (h:D.packet f):D.packet (slide F c f):=by
  obtain ⟨m,r,p,e⟩:=h
  refine ⟨slide_mem c (m.mono ((F.U c).continuous.comp_aestronglyMeasurable m.1)
    (.of_forall fun x=>by simp)),r,p,fun x k=>e x ?_⟩
  intro q;exact k (by simp [q,slide])

theorem frame (F:Free μ) (c:S) (n:ℕ) {f:S×α→X} (m:MemLp f 2 π₀):
    (∫ x,D.product n (slide F c f) x ∂π₀)=F.U c (back (D.column n f) c):=by
  have g:=(D.poly n f).data m
  have a:Integrable (fun x:S×α=>osc x.1 c • D.product n f x) π₀:=by
    refine g.1.norm.mono' ?_ (.of_forall fun _=>by simp [norm_smul])
    exact ((show Continuous (fun x:S=>osc x c) by unfold osc phase;fun_prop).measurable.comp
      measurable_fst).aestronglyMeasurable.smul g.1.1
  let U: X→L[ℂ] X:=(F.U c).toContinuousLinearEquiv.toContinuousLinearMap
  calc
    _ = ∫ x,U (osc x.1 c • D.product n f x) ∂π₀:=by
      apply integral_congr_ae;filter_upwards with x
      change _=F.U c (osc x.1 c • D.product n f x)
      rw [product,slide,product,map_smul,map_smul,smul_comm]
    _ = U (∫ x,osc x.1 c • D.product n f x ∂π₀):=U.integral_comp_comm a
    _ = _:=by rw [integral_prod _ a];simp only [integral_smul];rfl

def part (F:Free μ) (n:ℕ) (f:S×α→X) (c:S):X:=B.act (u.piece n) (F.U c (back (D.column n f) c))

theorem spatial_sum (F:Free μ) {f:S×α→X} (h:D.packet f) (c:S):
    HasSum (fun n=>D.part B u F n f c) (D.readout B u (slide F c f)):=by
  have a:=D.term_sum B u (D.slide_packet F c h)
  simp only [term,D.frame F c _ h.1] at a
  exact a


end Channel
end UV.Conversion
