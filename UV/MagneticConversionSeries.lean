import UV.MagneticConversionSize

/-! Identify a norm-summable L² series by its fiberwise sum. Simultaneous representatives are only taken over countably many partial sums. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {α β V:Type} [MeasurableSpace α] [MeasurableSpace β] {ν:Measure α} {σ:Measure β} [NormedAddCommGroup V]

theorem series_ae {f:ℕ→Lp V 2 ν} {v:Lp V 2 ν} (s:HasSum f v):
    ∃ k:ℕ→ℕ,StrictMono k ∧ ∀ᵐ x ∂ν,Tendsto (fun n=>∑ j ∈ Finset.range (k n),f j x) atTop (𝓝 (v x)):=by
  have q (n:ℕ): ∀ᵐ x ∂ν,(∑ j ∈ Finset.range n,f j : Lp V 2 ν) x=∑ j ∈ Finset.range n,f j x:=by
    induction n with
    | zero=>simp only [Finset.range_zero,Finset.sum_empty];exact Lp.coeFn_zero _ _ _
    | succ n ih=>
      filter_upwards [ih,Lp.coeFn_add (∑ j ∈ Finset.range n,f j) (f n)] with x a b
      rw [Finset.sum_range_succ,Finset.sum_range_succ,b,Pi.add_apply,a]
  obtain ⟨k,p,h⟩:=(tendstoInMeasure_of_tendsto_Lp s.tendsto_sum_nat).exists_seq_tendsto_ae
  refine ⟨k,p,?_⟩
  filter_upwards [h,ae_all_iff.mpr q] with x a b
  exact a.congr' (.of_forall fun n=>b _)

variable [InnerProductSpace ℂ V] [CompleteSpace V]
theorem mem_series {f:ℕ→α→V} (m:∀ n,MemLp (f n) 2 ν)
    (b:Summable (fun n=>size ν (f n))) {g:α→V} (s:∀ x,HasSum (fun n=>f n x) (g x)):
    MemLp g 2 ν:=by
  have p:Summable (fun n=>(m n).toLp (f n)):=by
    apply Summable.of_norm
    exact b.congr fun n=>(size_lp _).symm
  obtain ⟨k,h,q⟩:=series_ae p.hasSum
  refine (Lp.memLp (∑' n,(m n).toLp (f n))).ae_eq ?_
  have e:∀ᵐ x ∂ν,∀ n,(m n).toLp (f n) x=f n x:=ae_all_iff.mpr fun n=>(m n).coeFn_toLp
  filter_upwards [q,e] with x a d
  simp_rw [d] at a
  exact tendsto_nhds_unique a ((s x).tendsto_sum_nat.comp h.tendsto_atTop)


end UV.Conversion
