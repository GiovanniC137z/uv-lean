import UV.PhotonLimitBoxTest

/-! Uniform control of the sampled tempered distributions by a single gauge in both thermodynamic limits. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000
open Tempered Testing


def unitBound (δ:ℝ) (i:Fin 3):=slope δ*cost (axis i).val
def probeGauge:=gauge volume smearing
def priceBound (δ:ℝ):=budget (volume:Measure Event) (unitBound δ)

structure Reading (D:Law) (X:Tests→D.H) (δ:ℝ) where
  state:Testing.State D Tests
  reads:state.Reads X
  control:state.Controlled probeGauge (priceBound δ)
  transverse:∀ᵐ ω ∂D.μ,∀ f,state.z ω (grad f)=0

theorem limiting:
    Nonempty (Reading G.law (fun f=>G.potential f plain) (δ C q)):=by
  obtain ⟨R,a,b,c⟩:=G.law.vector_control volume smearing G.component
    (fun _=>G.field_ct.comp (point_ct _))
    (unitBound (δ C q)) (fun i x=>G.field_bound (point (axis i).val x))
    _ G.potential_repr grad G.transverse
  exact ⟨⟨R,a,b,c⟩⟩

variable (S:Cell) {D:Law} {d:ℝ} (L:Input→ₗ[ℝ] D.H)
theorem applied_integrable (v:Spatial) (f:Profile):
    Integrable (fun x=>f x • S.sample (point v x)):=by
  refine ((f.integrable (μ:=volume)).norm.mul_const (cost v)).mono'
    (f.continuous.smul (S.sample_cont.comp (point_ct v))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (sample_size ..) (norm_nonneg _)

theorem finite_reading (h:Maxwell D d L) (e:d<1):
    Nonempty (Reading D (fun f=>L (packed S f)) d):=by
  let A:=L.mkContinuous (slope d) (h.le e)
  let Y (i:Fin 3) (x:Event):=A (S.sample (point (axis i).val x))
  have r (f:Tests):L (packed S f)=∑ i,∫ x,smearing i f x • Y i x:=by
    rw [packed,map_sum]
    refine Finset.sum_congr rfl fun i _=>?_
    have t:=A.integral_comp_comm (applied_integrable S (axis i).val (restore (f i)))
    simp only [map_smul] at t
    exact t.symm
  have b (i:Fin 3) (x:Event):‖Y i x‖≤unitBound d i:=
    (h.le e _).trans (mul_le_mul_of_nonneg_left (sample_size ..) (slope_pos e).le)
  obtain ⟨R,a,u,c⟩:=D.vector_control volume smearing Y
    (fun _=>A.continuous.comp (S.sample_cont.comp (point_ct _)))
    (unitBound d) b _ r grad (by intro f;rw [packed_grad,map_zero])
  exact ⟨⟨R,a,u,c⟩⟩

end Family
end Cell
end UV.PhotonLimit
