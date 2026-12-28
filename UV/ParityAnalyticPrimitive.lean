import UV.ParityAnalyticLine
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Bounded horizontal slices admit a subsequence of primitives
converging everywhere to a Lipschitz function. The compactness
argument only needs convergence on the countable dense set of
rational points. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped NNReal
variable {C : ℝ≥0}

def primitive (g : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x,g t

theorem primitive_deriv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (primitive g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

theorem primitive_lip {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ x,|g x|≤C) :
    LipschitzWith C (primitive g) := by
  apply lipschitzWith_of_nnnorm_deriv_le (𝕜:=ℝ)
    (fun x => (primitive_deriv hg x).differentiableAt)
  intro x
  rw [(primitive_deriv hg x).deriv]
  exact (show ‖g x‖ ≤ (C:ℝ) by rw [Real.norm_eq_abs];exact h x)

theorem lip_subseq (P : ℕ → ℝ → ℝ) (hp : ∀ j,LipschitzWith C (P j))
    (h0 : ∀ j,P j 0=0) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ),StrictMono φ ∧ LipschitzWith C A ∧
      ∀ x,Tendsto (fun j => P (φ j) x) atTop (𝓝 (A x)) := by
  let f := fun j (q : ℚ) => P j q
  let K := fun q : ℚ => Metric.closedBall (0:ℝ) (C*|(q:ℝ)|)
  have hc : IsCompact (Set.pi univ K) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hk (j : ℕ) : f j∈Set.pi univ K := by
    intro q _
    change dist (P j q) 0 ≤ C*|(q:ℝ)|
    simpa only [h0,Real.dist_eq,sub_zero] using (hp j).dist_le_mul (q:ℝ) 0
  obtain ⟨a,_,φ,hφ,ha⟩ := hc.tendsto_subseq hk
  have hh (x : ℝ) : CauchySeq (fun j => P (φ j) x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ := ε / (3*((C:ℝ)+1))
    have hd : 0<δ := by unfold δ;positivity
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show x<x+δ from lt_add_of_pos_right _ hd)
    have hq : dist x (q:ℝ)<δ := by rw [Real.dist_eq,abs_of_neg (by linarith : x-(q:ℝ)<0)];linarith
    have hq' (j : ℕ) : dist (P j x) (P j q)<ε/3 := by
      apply ((hp j).dist_le_mul _ _).trans_lt
      have hh : dist x (q:ℝ)*(3*((C:ℝ)+1))<ε := (lt_div_iff₀ (by positivity)).mp hq
      nlinarith [dist_nonneg (x:=x) (y:=(q:ℝ))]
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
      (tendsto_pi_nhds.mp ha q).cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have ht : dist (P (φ m) q) (P (φ n) q)<ε/3 := hN m hm n hn
    exact (dist_triangle4 _ (P (φ m) q) (P (φ n) q) _).trans_lt
      (by rw [dist_comm (P (φ n) q)];linarith [hq' (φ m),hq' (φ n)])
  choose A hA using fun x => cauchySeq_tendsto_of_complete (hh x)
  refine ⟨φ,A,hφ,LipschitzWith.of_dist_le_mul fun x y => ?_,hA⟩
  exact le_of_tendsto ((hA x).dist (hA y)) (.of_forall fun j => (hp (φ j)).dist_le_mul x y)

def height (j : ℕ) := 1/(j+1:ℝ)
theorem height_pos (j : ℕ) : 0<height j := by unfold height;positivity

theorem height_zero : Tendsto height atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall height_pos⟩

theorem horizontal_subseq {F : ℂ → ℂ} (hf : UpperAnalytic F) (hb : InStrip F C) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ),StrictMono φ ∧ LipschitzWith C A ∧
      ∀ x,Tendsto (fun j => primitive (fun v => AtHeight F v (height (φ j))) x) atTop (𝓝 (A x)) := by
  apply lip_subseq _ (fun j => primitive_lip (horizontal_cont hf (height_pos j))
    (horizontal_bound hb (height_pos j)))
  intro j
  simp [primitive]

end UV.ParityFinish
