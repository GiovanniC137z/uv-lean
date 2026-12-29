import UV.MagneticConversionFrame

/-! The full spatial norm of the packet image is finite, including superpositions. The proof applies vector Plancherel before the noncommuting normal-coordinate measurement. -/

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


variable [SecondCountableTopology (Lp ℂ 2 μ)]
theorem packet_size (F:Free μ) (n:ℕ) {f:S×α→X} (m:MemLp f 2 π₀):
    MemLp (D.part B u F n f) 2 volume ∧
    size volume (D.part B u F n f)≤size mom (D.column n f):=by
  have g:=(D.poly n f).data m
  have a:Integrable (D.column n f) mom:=g.1.integral_prod_left
  have q:=back_vector a ((D.poly n f).col m).1
  have x:=size_le q.1 zero_le_one
    ((B.act (u.piece n)).continuous.comp (F.U_path (back_cont a))).aestronglyMeasurable
      (.of_forall fun c=>by
        simp only [Function.comp_apply,one_mul]
        exact (B.contract _ _).trans_eq ((F.U c).norm_map _))
  refine ⟨x.1,x.2.trans_eq ?_⟩
  rw [one_mul,size,size,q.2]

theorem domain (F:Free μ) {f:S×α→X} (h:D.packet f):
    MemLp (fun c=>D.readout B u (slide F c f)) 2 volume:=by
  apply mem_series (fun n=>(D.packet_size B u F n h.1).1) _ (D.spatial_sum B u F h)
  obtain ⟨m,r,p,q⟩:=h
  refine Summable.of_nonneg_of_le (fun _=>size_nn ..) ?_
    (((((budget_sum r).mul_left ((1+r)^5)).mul_left D.C).mul_right
        (size ν D.b)).mul_right (size π₀ f))
  exact fun n=>((D.packet_size B u F n m).2.trans (((D.local_bound n p q).col m).2))


end Channel
end UV.Conversion
