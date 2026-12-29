import UV.PhotonLimitLongSlab

/-! A measured family of closed-word currents together with a real Weyl insertion. The sampling space is arbitrary. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
namespace Comparison
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]

structure Sheet (X:Type) [MeasurableSpace X] where
  j:∀ k,Vacuum.Path k × X→ℝ
  mj:∀ k,Measurable (j k)
  p:X→ℝ
  mp:Measurable p

def Sheet.shift (U:Sheet X) {k:ℕ} (P:Vacuum.Path k) (q:ℝ):Sheet X where
  j:=U.j
  mj:=U.mj
  p x:=U.p x+q*U.j k (P,x)
  mp:=U.mp.add (measurable_const.mul ((U.mj k).comp (measurable_const.prodMk measurable_id)))

structure Params where
  m:ℝ
  σ:ℝ
  g:ℝ
  R:ℝ
  L:ℝ
  q:ℝ
  hs:0<σ
  hg:2*|g|<m
  hr:1≤R

def Sheet.lines (U:Sheet X) (x:X):Lines:=fun k P=>U.j k (P,x)
theorem Sheet.valid (U:Sheet X) (x:X):phases (U.lines x):=
  fun k=>(U.mj k).comp (measurable_id.prodMk measurable_const)

namespace Params
variable (D:Params) (U:Sheet X)
def size:=radius D.m D.σ D.g D.R D.L
def bound (k:ℕ):=capacity D.L D.R * price D.m D.σ D.g D.R k
def word (k:ℕ) (x:X):=contribution D.m D.σ D.g D.R D.L D.q (U.lines x k)
def value (x:X):=logAt D.m D.σ D.g D.R D.L D.q (U.lines x)

theorem price_good:Summable D.bound:=(price_sum D.hs D.hg D.hr).mul_left _
theorem word_le (k:ℕ) (x:X):‖D.word U k x‖≤D.bound k:=
  cycle_le D.hs D.hg D.hr D.L D.q (U.valid x k)
theorem value_le (x:X):|D.value U x|≤D.size:=
  log_abs D.hs D.hg D.hr D.L D.q (U.valid x)
theorem word_m (k:ℕ):Measurable (D.word U k):=by
  have h:Measurable (fun p:Vacuum.Path k × X=>
      signed D.m D.σ D.g D.R p.1 * cos (D.q * U.j k p)):=
    ((signed_meas _ _ _ _ _).comp measurable_fst).mul ((measurable_const.mul (U.mj k)).cos)
  exact (h.stronglyMeasurable.integral_prod_left' (μ:=words D.L D.R k)).measurable.div_const _

theorem value_m:Measurable (D.value U):=by
  apply Measurable.neg
  apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset ℕ))
    (f:=fun s x=>∑ i∈s,D.word U i x)
    (fun s=>Finset.measurable_sum _ fun i _=>D.word_m U i)
  exact tendsto_pi_nhds.mpr fun x=>(series_sum D.hs D.hg D.hr D.L D.q (U.valid x)).hasSum

end Params
end Comparison
end UV.PhotonLimit
