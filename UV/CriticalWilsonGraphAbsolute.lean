import UV.CriticalWilsonFreeWindow

/-! Every original signed Berezin and Wick pattern is absolutely summable in its unreduced momentum labels and integrable with the actual free spin factor of the same action. The determinant is kept once. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground) (a:B.Admitted G)
open UV.HeatLinkMarks.ElectricOrders
local notation "ν" => (volume:Measure DepthPoint)

def tilted (t:DepthPoint):=G.rho t*B.det t 0 0

theorem tilted_eq (t:DepthPoint):
    B.tilted G t=tiltedDensity B.D.reciprocal B.m B.α 0 G.u t.val:=by
  simp only [tilted,B.free_val,Ground.rho,tiltedDensity,zero_mul,sub_zero]

theorem tilted_meas:Measurable (B.tilted G):=by
  simp only [funext (B.tilted_eq G),tiltedDensity,powerLog]
  exact (G.continuous.measurable).mul
    (Real.continuous_exp.measurable.comp (((radialVacuumLog_measurable B.D.reciprocal B.m 1).comp
      (measurable_subtype_coe.pow_const B.α)).sub (measurable_const.mul
        (Real.measurable_log.comp measurable_subtype_coe))))

include a
theorem graph_gap: 2*B.α<G.d-1:=by
  rcases a with p|⟨p,_⟩ <;> unfold Ground.p at p <;> linarith [B.hα]

theorem absolute_graph_mass {Y:Shape} (R:Routing Y B.D.reciprocal):
    Integrable (fun t:DepthPoint=>B.tilted G t*graphMass R B.m (B.σ t) t.val) ν:=by
  have k:=div_pos (abs_pos.mpr G.hj) (sub_pos.mpr G.hd)
  have h:=shared_depth_graph R B.hm B.hα G.hd (abs_pos.mpr G.hj)
    G.u G.g G.cont G.tip G.interior G.first G.second (B.graph_gap G a) k (by
      rw [div_lt_div_iff_of_pos_right (sub_pos.mpr G.hd)];linarith [abs_pos.mpr G.hj])
  simp_rw [B.tilted_eq G]
  exact (integrableOn_iff_comap_subtypeVal (f:=fun r:ℝ=>
    tiltedDensity B.D.reciprocal B.m B.α 0 G.u r * graphMass R B.m (√(r^B.α)) r)
    measurableSet_Ioc).mp h.1

theorem absolute_patterns (p:Pattern B.D.reciprocal):
    (∀ t:DepthPoint,Summable (fun y=>‖p.term B.m (B.σ t) t.val y‖)) ∧
    Integrable (fun t:DepthPoint=>B.tilted G t*∑' y,‖p.term B.m (B.σ t) t.val y‖) ν:=by
  refine ⟨fun t=>(p.full_sum B.hm (B.pos t) t.property.1).1,?_⟩
  have u:=B.absolute_graph_mass G a p.graph.routing
  have m:Measurable (fun t:DepthPoint=>∑' z,‖p.graph.bareAmplitude B.m (B.σ t) t.val z‖):=by
    have s:Measurable B.σ:=continuous_sqrt.measurable.comp (measurable_subtype_coe.pow_const B.α)
    simpa only [ChordGraph.mass,one_mul] using p.graph.measurable_mask B.hm s (B.pos)
      measurable_subtype_coe (fun t:DepthPoint=>t.property.1) (W:=fun _=>1)
      (fun _=>zero_le_one) (fun _=>le_rfl)
  simp_rw [fun t=>(p.full_sum B.hm (B.pos t) t.property.1).2]
  apply (u.const_mul ‖p.scalar‖).mono'
    ((B.tilted_meas G).mul (measurable_const.mul m)).aestronglyMeasurable
  filter_upwards with t
  have d:0≤B.tilted G t:=mul_nonneg (rho_nn G _) (zero_le_one.trans (B.det_one t 0 0))
  rw [Real.norm_of_nonneg (mul_nonneg d (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _=>norm_nonneg _))),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (p.graph.joint_sum B.hm (B.pos t)
    t.property.1).2 d) (norm_nonneg _)

end Chords
end UV.CriticalWilson
