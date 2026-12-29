import UV.PhotonLimitDifferences

/-! Bernstein approximants to a positive moment sequence, realized recursively as finite positive measures. No spectral representation enters the construction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
variable {F:ℝ→ℝ} {a:ℝ} (h:Hankel F) (p:0≤a)

def coins (a:ℝ):ℕ→(ℝ→ℝ)→Measure ℕ
  | 0,G=>ENNReal.ofReal (G 0) • Measure.dirac 0
  | n+1,G=>coins a n (drop G a)+(coins a n (shift G a)).map Nat.succ

instance finite_coins (a:ℝ) (n:ℕ) (G:ℝ→ℝ):IsFiniteMeasure (coins a n G):=by
  induction n generalizing G with
  | zero=>exact ⟨by simp [coins,ENNReal.ofReal_lt_top]⟩
  | succ n ih=>
    haveI:=ih (drop G a)
    haveI:=ih (shift G a)
    rw [coins]
    infer_instance

theorem support (n:ℕ):∀ᵐ i ∂coins a n F,i≤n:=by
  induction n generalizing F with
  | zero=>
    rw [coins]
    simp [ae_iff]
  | succ n ih=>
    rw [coins,ae_add_measure_iff,ae_map_iff (measurable_of_countable Nat.succ).aemeasurable
      (Set.to_countable _).measurableSet]
    exact ⟨(ih (F:=drop F a)).mono fun _ h=>h.trans (Nat.le_succ n),
      (ih (F:=shift F a)).mono fun _ h=>Nat.succ_le_succ h⟩

theorem int_coins (n:ℕ) (f:ℕ→ℝ):Integrable f (coins a n F):=by
  induction n generalizing f F with
  | zero=>
    rw [coins]
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  | succ n ih=>
    rw [coins]
    exact (ih f).add_measure ((integrable_map_measure
      (measurable_of_countable f).aestronglyMeasurable
      (measurable_of_countable Nat.succ).aemeasurable).mpr (ih _))

theorem next (n:ℕ) (f:ℕ→ℝ):
    (∫ i,f i ∂coins a (n+1) F)=(∫ i,f i ∂coins a n (drop F a))+
      (∫ i,f (i+1) ∂coins a n (shift F a)):=by
  have r:=measurable_of_countable Nat.succ
  have t:=measurable_of_countable f
  rw [coins,integral_add_measure (int_coins ..) ((integrable_map_measure
    t.aestronglyMeasurable r.aemeasurable).mpr (int_coins ..)),
    integral_map r.aemeasurable t.aestronglyMeasurable]

end Spectral
end UV.PhotonLimit
