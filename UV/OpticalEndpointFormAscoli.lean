import UV.OpticalEndpointFormModulus

/-! Compactness in the scalar radial Hilbert space follows from uniform compactness of the r²-scaled functions on the closed interval. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band


open BoundedContinuousFunction

theorem precompact (x:ℕ→C ℂ) (B:ℝ)
    (b:∀ i,(∫ r,‖velocity (x i) r‖^2 ∂dr)≤B):
    ∃ k:ℕ→ℕ,StrictMono k ∧ CauchySeq (fun i=>curve (x (k i))):=by
  let A:=range fun i=>curve (x i)
  have s:∀ (f:BoundedContinuousFunction Edge ℂ) (y:Edge), f∈A → f y∈Metric.closedBall (0:ℂ) (√B):=by
    rintro f y ⟨i,rfl⟩
    let o:Edge:=⟨0,le_refl _,zero_le_one⟩
    have w:curve (x i) o=0:=by change scaled (x i) 0=0;simp [scaled]
    have l:=modulus _ (b i) y o
    rw [w,Subtype.dist_eq,Real.dist_eq,show o.val=0 from rfl,sub_zero,abs_of_nonneg y.property.1] at l
    exact l.trans (mul_le_of_le_one_left (sqrt_nonneg _)
      ((sqrt_le_sqrt y.property.2).trans (le_of_eq sqrt_one)))
  have e:UniformEquicontinuous (fun f:A=>⇑f.val):=by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε h
    have w:Continuous (fun r:ℝ=>√r*√B):=by fun_prop
    have u:Tendsto (fun r:ℝ=>√r*√B) (𝓝 0) (𝓝 0):=by simpa using w.tendsto 0
    obtain ⟨δ,p,q⟩:=Metric.eventually_nhds_iff.mp (u.eventually (gt_mem_nhds h))
    refine ⟨δ,p,fun y z j f=>?_⟩
    obtain ⟨i,m⟩:=f.property
    rw [←m]
    exact (modulus _ (b i) _ _).trans_lt (q (by simpa [Real.dist_eq,abs_of_nonneg dist_nonneg] using j))
  have k:=arzela_ascoli _ (isCompact_closedBall _ _) A s e.equicontinuous
  obtain ⟨_,_,l,m,n⟩:=k.tendsto_subseq (x:=fun i=>curve (x i)) (fun i=>subset_closure (mem_range_self i))
  exact ⟨l,m,n.cauchySeq⟩

end Lowest

end UV.WilsonForm
