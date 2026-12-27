import UV.ZeroWindowLimit
import UV.ZeroBorderTaylor
import UV.ZeroUniformJet

/-! A finite smooth determinant is continuous as a function of
the finite list of electric jets at zero. -/

noncomputable section
open Matrix Filter UV.ChargeGrowth UV.WilsonCharge UV.BoundedHop
open scoped ContDiff Topology
namespace UV.CellSpectrum

variable {J : Type} {L : Filter J}

theorem response_continuity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℂ} (hg : ContDiff ℝ ∞ G)
    {f : J → ℝ → E} {g : ℝ → E} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hh : ContDiff ℝ ∞ g)
    (n : ℕ) (he : ∀ k, k ≤ n →
      Tendsto (fun j => iteratedDeriv k (f j) 0) L (𝓝 (iteratedDeriv k g 0))) :
    Tendsto (fun j => response (G ∘ f j) n) L (𝓝 (response (G ∘ g) n)) := by
  have h0 : Tendsto (fun j => f j 0) L (𝓝 (g 0)) := by
    simpa only [iteratedDeriv_zero] using he 0 (Nat.zero_le _)
  have h (u : ℝ → E) (hu : ContDiff ℝ ∞ u) :=
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition (x:=(0:ℝ)) (i:=n)
      (contDiff_infty.mp hg n).contDiffAt (contDiff_infty.mp hu n).contDiffAt le_rfl
  simp only [response,fun j => h _ (hf j),h _ hh]
  apply Tendsto.div_const
  apply tendsto_finset_sum
  intro c _
  have hd := ((contDiff_infty.mp hg c.length).continuous_iteratedFDeriv'.tendsto _).comp h0
  exact hd.eval (tendsto_pi_nhds.mpr fun j => he _ (c.partSize_le j))

variable {K : Type} [Fintype K] [DecidableEq K]

theorem matrix_response_limit (f : J → ℝ → Matrix K K ℂ) (g : ℝ → Matrix K K ℂ)
    (hf : ∀ j i r, ContDiff ℝ ∞ (fun t => f j t i r))
    (hg : ∀ i r, ContDiff ℝ ∞ (fun t => g t i r))
    (n : ℕ) (h : ∀ i r k, k ≤ n →
      Tendsto (fun j => iteratedDeriv k (fun t => f j t i r) 0) L
        (𝓝 (iteratedDeriv k (fun t => g t i r) 0))) :
    Tendsto (fun j => response (fun t => (f j t).det) n) L
      (𝓝 (response (fun t => (g t).det) n)) := by
  have hF j := simultaneous (fun i r t => f j t i r) (hf j)
  have hG := simultaneous (fun i r t => g t i r) hg
  apply response_continuity polyDet_smooth (fun j => (hF j).1) hG.1 n
  intro k hk
  simp only [fun j => (hF j).2 k,hG.2 k]
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun r => h i r k hk

variable {P : Type} [Fintype P] [DecidableEq P]

theorem anchored_response_limit (U : Matrix P K ℂ) (V : Matrix K P ℂ)
    (f : J → ℝ → Matrix K K ℂ) (g : ℝ → Matrix K K ℂ)
    (hf : ∀ j i r, ContDiff ℝ ∞ (fun t => f j t i r))
    (hg : ∀ i r, ContDiff ℝ ∞ (fun t => g t i r))
    (n : ℕ) (h : ∀ i r k, k ≤ n →
      Tendsto (fun j => iteratedDeriv k (fun t => f j t i r) 0) L
        (𝓝 (iteratedDeriv k (fun t => g t i r) 0))) :
    Tendsto (fun j => response (fun t => (fromBlocks (f j t) V (-U) 0).det) n) L
      (𝓝 (response (fun t => (fromBlocks (g t) V (-U) 0).det) n)) := by
  refine matrix_response_limit (fun j t => fromBlocks (f j t) V (-U) 0)
    (fun t => fromBlocks (g t) V (-U) 0) ?_ ?_ n ?_
  · rintro j (i|i) (r|r)
    · exact hf j i r
    all_goals exact contDiff_const
  · rintro (i|i) (r|r)
    · exact hg i r
    all_goals exact contDiff_const
  · rintro (i|i) (r|r) k hk
    · exact h i r k hk
    all_goals exact tendsto_const_nhds

end UV.CellSpectrum