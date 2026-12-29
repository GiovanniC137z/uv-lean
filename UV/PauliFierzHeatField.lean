import UV.PauliFierzCalculus
import UV.PauliFierzContinuity

/-! Joint measurability of exact heat columns. On the auxiliary negative-time half-line the multiplier is held constant at the identity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {Ω:Type} [MeasurableSpace Ω] [SecondCountableTopology X]
  {R:Ω→X →L[ℂ] X} (sa:∀ i,IsSelfAdjoint (R i))
  (m:∀ z:X,Measurable (fun i=>⟪z,R i z⟫.re))

include sa m
theorem joint_heat (p:∀ i,(R i).IsPositive) (d:∀ i,DenseRange (R i)) (v:X):
    StronglyMeasurable (fun z:ℝ × Ω=>heat (R z.2) z.1 v):=by
  apply stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u:=fun t i=>heat (R i) t v)
  · intro i
    have h:(fun t=>heat (R i) t v)=(fun t=>heat (R i) (max t 0) v):=by
      funext t
      rcases le_total 0 t with b|b
      · rw [max_eq_left b]
      rw [max_eq_right b]
      simp [heat,ht,not_lt.mpr b]
    rw [h]
    exact (heat_continuous (sa i) v (p i) (d i)).comp_continuous
      (continuous_id.max continuous_const) (fun t=>le_max_right t (0:ℝ))
  exact fun t=>cfc_sm sa m (ht_cont t) v

end UV.PauliFierz.Spectral
