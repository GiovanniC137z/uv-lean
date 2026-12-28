import UV.ZeroKuboVacSusceptibility
import UV.ZeroKuboVacSmear

/-! The two-sided susceptibility in the neutral two-band preparation, including limits of smeared forms. Only passage to a limiting covariance assumes its convergence. A construction of a stationary infinite-volume state is a distinct assertion. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a m σ g : ℝ}

def connected (hr : 0<R) (ha : 0<a) (m σ g L q : ℝ) (F : FieldTest) :=
  variance (white Key) (matter hr ha m σ g L q) (tested hr F)

def slabForm (ha : 0<a) (m σ g q δ : ℝ) :=
  ∀ (R : ℝ) (hR : 1≤R) (L : ℝ) (f : Test),Admissible R f →
    Between δ (maxwell R f)
      (measured (zero_lt_one.trans_le hR) ha m σ g L q (coefficients (zero_lt_one.trans_le hR) f))

theorem physical_form (ha : 0<a) (q δ : ℝ) (h : slabForm ha m σ g q δ)
    (hR : 1≤R) (L : ℝ) (F : FieldTest) (hf : Admissible R (spectrum R F)) :
    Between δ (maxwell R (spectrum R F))
      (connected (zero_lt_one.trans_le hR) ha m σ g L q F) :=
  h R hR L _ hf

theorem limiting_form (ha : 0<a) (q δ : ℝ) (h : slabForm ha m σ g q δ)
    {I : Type*} {l : Filter I} [l.NeBot]
    (r L : I → ℝ) (hR : ∀ i,1≤r i) (f : I → Test)
    (hf : ∀ i,Admissible (r i) (f i)) {M V : ℝ}
    (hM : Tendsto (fun i => maxwell (r i) (f i)) l (𝓝 M))
    (hV : Tendsto (fun i => measured (zero_lt_one.trans_le (hR i)) ha m σ g (L i) q
      (coefficients (zero_lt_one.trans_le (hR i)) (f i))) l (𝓝 V)) :
    Between δ M V :=
  between_limit hM hV (Eventually.of_forall fun i => h (r i) (hR i) (L i) _ (hf i))

theorem neutral_susceptibility (hs : 0<σ) (hg : 2*|g|<m) :
    ∃ c : ℝ,0<c ∧ ∀ (a : ℝ) (ha : 0<a) (q : ℝ),slabForm ha m σ g q (c*q^2) := by
  obtain ⟨C,hC,h⟩ := uniform_budget hs hg
  have hp : 0<C+1 := by linarith
  refine ⟨52192*(C+1),by positivity,fun a ha q R hR L f hf => ?_⟩
  have hr := zero_lt_one.trans_le hR
  have hm := maxwell_sum hr hf
  rw [←hm.tsum_eq]
  exact exact_between hr ha hs hg hR hp.le ((h R hR).2.trans (by linarith))
    L q _ hm.summable

end UV.SlabPhoton.Vacuum
