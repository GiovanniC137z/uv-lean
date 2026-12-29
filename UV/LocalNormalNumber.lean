import UV.LocalNormalBessel

/-! Sum over a complete orthonormal family of output Fock slots. This is an infinite Parseval sum and has no occupation or momentum cutoff. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {W:Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
namespace Frame
variable {F:NormalField} (A:Frame F W) (D:Region)

theorem trace_estimate (u:ℕ→W) {N:ℝ} (e:HasSum (fun i=>‖u i‖^2) N)
    {r:S→ℝ} (l:∀ x,HasSum (fun i=>‖⟪A.ξ x,u i⟫‖^2) (r x)):
    Integrable r D.μ ∧ (∫ x,r x ∂D.μ)≤cost F*N:=by
  let g:=fun i x=>‖A.f (u i) x‖^2
  have v (x:S):HasSum (fun i=>g i x) (r x):=l x
  have m:Measurable r:=by
    apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset ℕ))
      (f:=fun s x=>∑ i∈s,g i x)
    · intro s;exact Finset.measurable_fun_sum _ (fun i _=>((A.f_cont _).norm.pow 2).measurable)
    exact tendsto_pi_nhds.mpr v
  have k (x:S):0≤r x:=by rw [←(v x).tsum_eq];exact tsum_nonneg (fun _=>sq_nonneg _)
  constructor
  · refine (integrable_const N).mono' m.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (k x)]
    exact hasSum_le (fun i=>pow_le_pow_left₀ (norm_nonneg _) (A.f_le (u i) x) 2) (v x) e
  have b (i:ℕ):(∫ x,g i x ∂D.μ)≤cost F*‖u i‖^2:=A.bessel D (u i)
  have a:=e.mul_left (cost F)
  have j:Summable (fun i=>∫ x,g i x ∂D.μ):=
    Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>sq_nonneg _)) b a.summable
  have w:Summable (fun i=>∫ x,‖g i x‖ ∂D.μ):=by
    simp only [g,Real.norm_of_nonneg (sq_nonneg _)];exact j
  have h:=integral_tsum_of_summable_integral_norm (F:=g) (fun i=>A.f_i D (u i)) w
  simp_rw [show ∀ x,(∑' i,g i x)=r x from fun x=>(v x).tsum_eq] at h
  rw [←h]
  exact (j.tsum_le_tsum b a.summable).trans_eq a.tsum_eq

end Frame
end UV.LocalNormal
