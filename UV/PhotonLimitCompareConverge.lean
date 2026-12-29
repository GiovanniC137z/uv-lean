import UV.PhotonLimitCompareWord

/-! Convergence of all Weyl insertions closed under adding a polygon persists after multiplication by any finite power of the logarithm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
namespace Comparison
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (D:Params) (U:ℕ→Sheet X) (V:Sheet Y)

theorem next (r:ℕ) (h:∀ k (P:Vacuum.Path k) q,Tendsto
    (fun n=>D.moment μ ((U n).shift P q) r) atTop (𝓝 (D.moment ν (V.shift P q) r))):
    Tendsto (fun n=>D.moment μ (U n) (r+1)) atTop (𝓝 (D.moment ν V (r+1))):=by
  have a (k:ℕ):Tendsto (fun n=>∫ x,D.attach (U n) r k x ∂μ)
      atTop (𝓝 (∫ x,D.attach V r k x ∂ν)):=by
    simp only [Params.attach_eq]
    refine Tendsto.div_const (Tendsto.neg ?_) _
    apply tendsto_integral_of_dominated_convergence
      (fun P=>|signed D.m D.σ D.g D.R P| *D.size^r)
    · exact fun n=>(D.factor_int μ (U n) r k).integral_prod_left.1
    · exact (absolute D.hs D.hg D.hr D.L (2*k+1)).1.mul_const _
    · exact fun n=>ae_of_all _ fun P=>(norm_integral_le_of_norm_le_const
        (ae_of_all μ (D.factor_b (U n) r P))).trans (by simp)
    refine ae_of_all _ fun P=>?_
    simp only [Params.factor_eq]
    exact tendsto_const_nhds.mul (((h k P _).add (h k P _)).div_const _)
  rw [D.recur ν V r]
  change Tendsto (fun n=>∫ x,D.monomial (U n) (r+1) x ∂μ) _ _
  simp_rw [Params.recur_at]
  exact limit_expect μ _ _ (D.price_good.mul_right _) (fun n=>D.attach_meas (U n) r)
    (fun n=>D.attach_bound (U n) r) a

structure Stable (J:(ℕ→Sheet X)→Sheet Y→Prop):Prop where
  base:∀ A B,J A B→Tendsto (fun n=>∫ x,character ((A n).p x) ∂μ)
    atTop (𝓝 (∫ x,character (B.p x) ∂ν))
  shift:∀ A B,J A B→∀ k (P:Vacuum.Path k) q,J (fun n=>(A n).shift P q) (B.shift P q)

variable {μ ν U V} {J:(ℕ→Sheet X)→Sheet Y→Prop}
theorem Stable.moment (s:Stable μ ν J) (h:J U V) (r:ℕ):
    Tendsto (fun n=>D.moment μ (U n) r) atTop (𝓝 (D.moment ν V r)):=by
  induction r generalizing U V with
  | zero=>simpa only [Params.moment,Params.monomial,pow_zero,one_mul] using s.base _ _ h
  | succ r ih=>exact next μ ν D U V r fun k P q=>ih (s.shift _ _ h k P q)

end Comparison
end UV.PhotonLimit
