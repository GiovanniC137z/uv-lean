import UV.OpticalEndpointOrderedSum

/-! Jointly measurable logarithmic sums and the positive real determinant, with the path wall enforced before integration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabOrder
open scoped Classical
variable {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {A:Ω→Flux} {u:Ω→ℝ}

theorem ordered_m (mp:Measurable p) (ma:flux_m A) (me:Measurable u) (n:ℕ) :
    Measurable (fun x=>M.orderedCycle (p x) (A x) (u x) n) := by
  have b:Measurable (fun x:Ω × (Idx n→TwoBandPoint)=>M.orderedWord (p x.1) (A x.1) (u x.1) n x.2) :=
    Finset.measurable_prod _ fun i _=>M.edge_m (p:=fun x:Ω × (Idx n→TwoBandPoint)=>p x.1)
      (mp.comp measurable_fst) (flux_comp ma measurable_fst) (me.comp measurable_fst)
      (decide (i.val%2=0)) ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply (i+1)).comp measurable_snd)
  exact (b.stronglyMeasurable.integral_prod_right' (ν:=M.polygonLaw n)).measurable

def realPartition (p:M.Path) (A:Flux) (e:ℝ) :=
  if M.inside p then M.orderedDet p A e else (0:ℝ)

theorem partition_m (small:2*|M.g|<M.m) (mp:Measurable p) (ma:flux_m A) (me:Measurable u) :
    Measurable (fun x=>M.realPartition (p x) (A x) (u x)) := by
  obtain ⟨_,_,b⟩:=M.log_series small
  let Z:=fun n (x:Ω)=>M.orderedCycle (p x) (A x) (u x) n/((n:ℂ)+1)
  let S:=fun (s:Finset ℕ) (x:Ω)=>if M.inside (p x) then exp (-(∑ n∈s,Z n x)).re else 0
  have h (s:Finset ℕ) : Measurable (S s):=Measurable.ite (M.inside_m.preimage mp)
    (Complex.measurable_re.comp (Finset.measurable_sum s fun n _=>
      (M.ordered_m mp ma me n).div_const _).neg).exp measurable_const
  apply measurable_of_tendsto_metrizable' atTop h
  apply tendsto_pi_nhds.mpr
  intro x
  by_cases c:M.inside (p x)
  · simp only [S,realPartition,if_pos c]
    have l:Tendsto (fun i:Finset ℕ=>-∑ n∈i,Z n x) atTop (𝓝 (M.orderedLog (p x) (A x) (u x))):=
      Tendsto.neg ((b (p x) c (A x) (u x)).2.1.hasSum)
    exact (Real.continuous_exp.tendsto _).comp ((Complex.continuous_re.tendsto _).comp l)
  · simp only [S,realPartition,if_neg c]
    exact tendsto_const_nhds

theorem partition_pos (p:M.Path) (h:M.inside p) (A:Flux) (e:ℝ) :
    0<M.realPartition p A e := by
  rw [realPartition,if_pos h]
  exact (M.ordered_positive ..).2

theorem partition_b (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,∀ A:Flux,∀ e:ℝ,
      ‖M.realPartition p A e‖≤exp (C*M.B p) := by
  obtain ⟨C,c,b⟩:=M.det_envelope small
  refine ⟨C,c,fun p A e=>?_⟩
  unfold realPartition
  split
  · rename_i h
    rw [Real.norm_of_nonneg (b p h A e).1.le]
    exact (b p h A e).2
  · rw [norm_zero]
    exact exp_nonneg _

end Model

end UV.OpticalMoment
