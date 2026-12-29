import UV.PhotonLimitMeanSquare

/-! Weighting by any strictly positive square-integrable function gives an almost-everywhere compactness result for bounded scalar kernels. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace ConvexLimit
variable {X:Type} [MeasurableSpace X] {μ:Measure X}

theorem joint (f:ℕ→X→ℝ) (m:∀ n,Measurable (f n)) {M:ℝ} (a:∀ n x,|f n x|≤M)
    (w:X→ℝ) (d:MemLp w 2 μ) (p:∀ x,0<w x):
    ∃ r:ℕ→ℕ,Tendsto r atTop atTop ∧ ∃ B:∀ n,Blend (r n),∃ g:X→ℝ,Measurable g ∧
      ∀ᵐ x ∂μ,Tendsto (fun n=>(B n).avg (fun i=>f i x)) atTop (𝓝 (g x)):=by
  have h:=d.mul_const M
  have z (i:ℕ) (x:X):‖w x*f i x‖≤w x*M:=by
    rw [norm_mul,Real.norm_of_nonneg (p _).le,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (a i x) (p x).le
  have l (i:ℕ):MemLp (fun x=>w x*f i x) 2 μ:=
    h.mono' (d.1.mul (m i).aestronglyMeasurable) (ae_of_all _ (z i))
  let F (i:ℕ):=(l i).toLp _
  have b (i:ℕ):‖F i‖≤‖h.toLp _‖:=by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(l i).coeFn_toLp,h.coeFn_toLp] with x u v
    rw [show F i x=_ from u,v]
    exact (z i x).trans (le_abs_self _)
  obtain ⟨r,t,B,g,q⟩:=convergence F b
  refine ⟨r,t,B,fun x=>g x/d.1.mk w x, (Lp.stronglyMeasurable g).measurable.div d.1.stronglyMeasurable_mk.measurable,?_⟩
  filter_upwards [q,d.1.ae_eq_mk,ae_all_iff.mpr fun i=>(l i).coeFn_toLp] with x u v e
  rw [←v]
  refine (u.div_const (w x)).congr (fun n=>?_ )
  dsimp only [F]
  simp only [Blend.scalar,e,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _=>by have :=p x;field_simp

end ConvexLimit
end UV.PhotonLimit
