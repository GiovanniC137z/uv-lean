import UV.PhotonLimitBlend
import UV.PhotonLimitStrong

/-! A joint subsequence of finite tail averages converges almost everywhere, with no compactness hypothesis on the base measure. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace ConvexLimit
variable {X:Type} [MeasurableSpace X] {μ:Measure X}

theorem finite_sum {J:Type} (s:Finset J) (f:J→Lp ℝ 2 μ):
    ⇑(∑ i∈s,f i)=ᵐ[μ] fun q=>∑ i∈s,f i q:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact Lp.coeFn_zero ..
  | insert i s a h=>
    simp only [Finset.sum_insert a]
    filter_upwards [Lp.coeFn_add (f i) (∑ j∈s,f j),h] with x e b
    rw [e,Pi.add_apply,b]

theorem Blend.at_point {n:ℕ} (B:Blend n) (f:ℕ→Lp ℝ 2 μ):
    ⇑(B.avg f)=ᵐ[μ] fun x=>B.avg (fun i=>f i x):=by
  refine (finite_sum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun j=>Lp.coeFn_smul (B.w j) (f (B.i j)))] with x e
  exact Finset.sum_congr rfl fun i _=>e i

theorem convergence (f:ℕ→Lp ℝ 2 μ) {M:ℝ} (p:∀ i,‖f i‖≤M):
    ∃ r:ℕ→ℕ,Tendsto r atTop atTop ∧ ∃ B:∀ n,Blend (r n),∃ g:Lp ℝ 2 μ,
      ∀ᵐ x ∂μ,Tendsto (fun n=>(B n).avg (fun i=>f i x)) atTop (𝓝 (g x)):=by
  obtain ⟨v,b,z,h⟩:=minima f p
  choose W a using fun n=>Blend.realize f (b n)
  obtain ⟨r,l,t⟩:=(tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae'
  refine ⟨r,l,fun n=>W (r n),z,?_⟩
  filter_upwards [t,ae_all_iff.mpr (fun n=>(W n).at_point f)] with x u e
  refine u.congr (fun n=>?_ )
  simpa only [a] using (e (r n))

end ConvexLimit
end UV.PhotonLimit
