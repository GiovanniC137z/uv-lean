import UV.MagneticConversionRead

/-! Strong measurability of a width-dependent multiplier applied to a varying input. Only the normal coordinate itself has to be measurable. -/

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
namespace Chart
variable (B:Chart μ η)


theorem measurable_actual {α:Type} [MeasurableSpace α] {ν:Measure α}
    (u:Ratio Λ) {f:α→X} (m:AEStronglyMeasurable f ν)
    {d:α→ℝ} (p:∀ x,0≤d x) (h:Measurable d):
    AEStronglyMeasurable (fun x=>B.act (u.actual (d x) (p x)) (f x)) ν:=by
  apply aestronglyMeasurable_of_tendsto_ae (f:=fun n x=>∑ j ∈ Finset.range n,
    (decay j (d x):ℂ) • B.act (u.piece j) (f x)) (u:=atTop)
  · intro n
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    have r:Measurable (fun x=>(decay j (d x):ℂ)):=by unfold decay;fun_prop
    exact r.aestronglyMeasurable.smul ((B.act (u.piece j)).continuous.comp_aestronglyMeasurable m)
  exact .of_forall fun x=>(B.exp_sum u (p x) (f x)).tendsto_sum_nat

theorem bounded_actual {α:Type} [MeasurableSpace α] {ν:Measure α}
    (u:Ratio Λ) {d:α→ℝ} (p:∀ x,0≤d x) (h:Measurable d) {f:α→ℂ}
    (a:Integrable f ν) (m:MemLp f 2 ν) (w:X):
    Integrable (fun x=>f x • B.act (u.actual (d x) (p x)) w) ν ∧
    MemLp (fun x=>f x • B.act (u.actual (d x) (p x)) w) 2 ν ∧
    size ν (fun x=>f x • B.act (u.actual (d x) (p x)) w)≤‖w‖*size ν f:=by
  have e:=a.1.smul (B.measurable_actual u (f:=fun _=>w) aestronglyMeasurable_const p h)
  have b x:‖f x • B.act (u.actual (d x) (p x)) w‖≤‖w‖*‖f x‖:=by
    rw [norm_smul,mul_comm ‖w‖]
    exact mul_le_mul_of_nonneg_left (B.contract ..) (norm_nonneg _)
  exact ⟨(a.norm.const_mul _).mono' e (.of_forall b),size_le m (norm_nonneg _) e (.of_forall b)⟩


end Chart
end UV.Conversion
