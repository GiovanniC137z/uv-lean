import UV.OpticalAngularVacuumChange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Two closed realizations with equal unshifted test energy have equal transfers. Pair one forward solution with a backward solution on a finite interval, then use density of the operator domains. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] {ι:D→ₗ[ℂ] X} {q r:D→D→ℂ}
variable (c:Closed ι q) (d:Closed ι r) (s t:ℝ)

variable (a:Trial ι q) (b:Trial ι r) (h:EqualEnergy c d s t)
include a b h

theorem reverse_pair {u v x y:X} (f:c.graph s u v) (g:d.graph t x y)
    {T:ℝ} (p:0≤T):
    ⟪evolve c s T u,x⟫=⟪u,evolve d t T x⟫:=by
  let P:=fun z:ℝ=>⟪evolve c s z u,evolve d t (T-z) x⟫
  have k:ContinuousOn P (Icc 0 T):=by
    have w:ContinuousOn (fun z=>evolve d t (T-z) x) (Icc 0 T):=
      (evolve_continuous d t b x).comp (continuousOn_const.sub continuousOn_id)
        (fun _ z=>sub_nonneg.mpr z.2)
    exact ((evolve_continuous c s a u).mono Icc_subset_Ici_self).inner w
  have e (z:ℝ) (hz:z∈Ioo (0:ℝ) T):HasDerivAt P (0:ℂ) z:=by
    have k₁:=strong_equation c s a f hz.1
    have k₂:HasDerivAt (fun w=>evolve d t (T-w) x) (evolve d t (T-z) y) z:=by
      have l:HasDerivAt (fun w:ℝ=>T-w) (-1) z:=(hasDerivAt_id' z).const_sub T
      have m:=(strong_equation d t b g (sub_pos.mpr hz.2)).scomp z l
      simpa only [Function.comp_def,neg_smul,one_smul,neg_neg] using m
    have l:=(d.adjoint_graph t _ _).mpr
      (graph_inclusion c d s t h _ _ (evolve_graph c s f z)) _ _
      (evolve_graph d t g (T-z))
    have j:=k₁.inner ℂ k₂
    rw [inner_neg_left,l,add_neg_cancel] at j
    exact j
  have m:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p k
    (f':=fun _=>0) e intervalIntegrable_const
  simp only [intervalIntegral.integral_zero,P,sub_self,sub_zero,start,
    ContinuousLinearMap.one_apply] at m
  exact sub_eq_zero.mp m.symm

theorem equal_transfer {T:ℝ} (p:0≤T):evolve c s T=evolve d t T:=by
  apply ContinuousLinearMap.ext
  intro v
  refine (c.dense_R a).induction_on v (isClosed_eq (evolve c s T).continuous
    (evolve d t T).continuous) ?_
  intro x
  apply ext_inner_right ℂ
  intro u
  refine (d.dense_R b).induction_on u (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) ?_
  intro z
  exact (reverse_pair c d s t a b h (c.recover s x) (d.recover t z) p).trans
    (evolve_swap d t _ _ T).symm

end UV.WilsonForm.AngularVacuum
