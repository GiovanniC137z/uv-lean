import UV.PhotonLimitDerivatives

/-! An arbitrary bounded time profile can have a cusp on the coincidence plane. Only line derivatives in spatial directions are used. -/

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


structure Envelope where
  k:ℝ→ℝ
  ct:Continuous k
  bound:∃ M,∀ t,|k t|≤M

namespace Envelope
variable (b:Envelope) (u:Spatial) (r:ℝ)

def tone (x:Event):=b.k x.1*cos (⟪u,x.2⟫+r)

theorem line (i:Fin 3) (x:Event):
    HasLineDerivAt ℝ (b.tone u r) (u i*b.tone u (r+π/2) x) x (0,(axis i).val):=by
  have e:⟪u,(axis i).val⟫=u i:=by simp [axis,EuclideanSpace.inner_single_right]
  have a:HasDerivAt (fun t:ℝ=>⟪u,x.2⟫+t*u i+r) (u i) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add ⟪u,x.2⟫).add_const r
  have s:=a.cos.const_mul (b.k x.1)
  rw [show u i*b.tone u (r+π/2) x=b.k x.1*(-sin (⟪u,x.2⟫+(0:ℝ)*u i+r)*u i) by
    rw [tone,←add_assoc,Real.cos_add_pi_div_two];ring]
  unfold HasLineDerivAt
  convert s using 1
  funext t
  simp [tone,inner_add_right,real_inner_smul_right,e]

theorem tone_int (f:Profile):Integrable (fun x=>b.tone u r x*f x):=by
  obtain ⟨M,h⟩:=b.bound
  apply (f.integrable (μ:=volume)).bdd_mul
  · have h:=b.ct; unfold tone;fun_prop
  refine ⟨M,fun x=>?_⟩
  rw [Real.norm_eq_abs,tone,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (h _)

def listen (f:Profile):=∫ x,b.tone u r x*f x
end Envelope

end Family
end Cell
end UV.PhotonLimit
