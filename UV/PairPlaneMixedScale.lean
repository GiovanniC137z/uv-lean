import UV.PairPlaneMixedExpansion

/-! Factors depending on the original transfer are extracted once per square-free label, outside the switches. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def scaleModes (c : Amplitude n) (P : Modes n) : Modes n :=
  fun i => c i • P i

def Scales (c : Amplitude n) (J K : Family n) : Prop :=
  ∀ S, K S = (∏ i ∈ S, c i) • J S

theorem Scales.act_eq {c : Amplitude n} {J K : Family n} (h : Scales c J K) (P : Modes n) :
    Scales c (act P J) (act (scaleModes c P) K) := by
  intro S
  rw [act,act,h,map_smul,smul_add,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h,scaleModes,LinearMap.smul_apply,map_smul,smul_smul,
    mul_comm (c i),Finset.prod_erase_mul _ _ hi]

theorem scales_evolution (c : Amplitude n) (P : Modes n) (j : ℕ) (u : Fin (j+1) → ℝ) :
    Scales c (evolution P j u) (evolution (scaleModes c P) j u) := by
  induction j with
  | zero =>
    intro S
    by_cases h : S = ∅ <;> simp [evolution,seed,h]
  | succ j ih =>
    intro S
    have h := ih (Fin.tail u)
    simp only [evolution]
    rw [((h.act_eq P).act_eq P) S,h S,map_smul,← smul_sub,map_smul]

theorem top_scale (c : Amplitude n) (P : Modes n) (u : Fin (j+1) → ℝ) :
    top (scaleModes c P) u = (∏ i, c i) • top P u :=
  scales_evolution c P j u _

end UV.PairPlane.Rooted
