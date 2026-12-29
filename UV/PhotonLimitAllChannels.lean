import UV.PhotonLimitAverageLimit

/-! One common positive averaging scheme for a countable array, with a single exceptional null set. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace ConvexLimit
variable {X:Type} [MeasurableSpace X] {μ:Measure X}

theorem arrays {J:Type} [Countable J] [Nonempty J] [SFinite μ]
    (f:ℕ→J→X→ℝ) (m:∀ n j,Measurable (f n j)) {M:ℝ} (a:∀ n j x,|f n j x|≤M)
    (w:X→ℝ) (c:Measurable w) (d:Integrable w μ) (p:∀ x,0<w x):
    ∃ r:ℕ→ℕ,Tendsto r atTop atTop ∧ ∃ B:∀ n,Blend (r n),∃ g:J→X→ℝ,(∀ j,Measurable (g j)) ∧
      ∀ᵐ x ∂μ,∀ j,Tendsto (fun n=>(B n).avg (fun i=>f i j x)) atTop (𝓝 (g j x)):=by
  obtain ⟨s,k⟩:=exists_surjective_nat J
  obtain ⟨t,v⟩:=k.hasRightInverse
  let z (i:ℕ):ℝ:=(1/2)^i
  have b:Integrable z Measure.count:=by
    rw [integrable_count_iff]
    exact (summable_geometric_of_lt_one (by norm_num:(0:ℝ)≤1/2) (by norm_num)).norm
  let u (x:ℕ×X):=√(z x.1*w x.2)
  have e (x:ℕ×X):0<z x.1*w x.2:=by have :=p x.2;unfold z;positivity
  have l:MemLp u 2 (Measure.count.prod μ):=by
    have y:Measurable u:=((measurable_of_countable z).comp measurable_fst |>.mul
      (c.comp measurable_snd)).sqrt
    rw [memLp_two_iff_integrable_sq y.aestronglyMeasurable]
    exact (b.mul_prod d).congr (ae_of_all _ fun x=>(Real.sq_sqrt (e x).le).symm)
  obtain ⟨r,h,B,g,o,y⟩:=joint (fun i (x:ℕ×X)=>f i (s x.1) x.2)
    (fun i=>measurable_from_prod_countable_right (fun n=>m i (s n)))
    (fun i x=>a _ _ _) u l (fun x=>Real.sqrt_pos.mpr (e x))
  refine ⟨r,h,B,fun j x=>g (t j,x),fun j=>o.comp (measurable_const.prodMk measurable_id),?_⟩
  have z₁:=Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod y)
  exact ae_all_iff.mpr fun j=>by simpa only [v j] using z₁ (t j)

end ConvexLimit
end UV.PhotonLimit
