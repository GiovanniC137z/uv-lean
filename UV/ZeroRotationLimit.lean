import UV.ZeroRotationTransverse

/-! A single Maxwell coefficient for all directions. Its value is obtained by taking the continuum limit first, testing the transverse unit at index one and using a vanishing sequence along axis zero. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

structure Approach (v : UnitVector K) (k : ℕ → K) : Prop where
  soft : Tendsto k atTop (𝓝 0)
  ne : ∀ n,k n≠0
  axis : Tendsto (fun n => ‖k n‖⁻¹ • k n) atTop (𝓝 v.val)

def testRay (v : UnitVector K) (n : ℕ) : K := (1/((n:ℝ)+1)) • v.val

theorem test_soft (v : UnitVector K) : Approach v (testRay v) := by
  have hn (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  have he (n) : ‖testRay v n‖ = 1/((n:ℝ)+1) := by
    rw [testRay,norm_smul,v.property,mul_one,Real.norm_of_nonneg (hn n).le]
  refine ⟨?_,fun n => norm_pos_iff.mp (by rw [he]; exact hn n),?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [he]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · simp_rw [he]
    exact tendsto_const_nhds.congr fun n => (inv_smul_smul₀ (hn n).ne' v.val).symm

variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V] (G : HeatSewing h t V (Fin 2))
variable {m a : ℝ} (hm : 0<m) (ha : 0<a) (e : ℝ)
  {T : Fin t → Chord h →L[ℝ] K} (hL : ∀ i,T i≠0)

def scalarTest (a m e : ℝ) (T : Fin t → Chord h →L[ℝ] K) (c : ℂ) :=
  Tendsto (fun n => tensor G a m e basic 1 1 (testRay (osAxis 0) n) T 0) atTop (𝓝 c)

include hm ha hL

theorem tensor_component (B : Motion) (i j : Fin 4) :
    ∃ c : ℂ, ∀ k : ℕ → K, Approach (frameUnit B 0) k →
      ∀ δ : ℕ → Fin t → K,Tendsto δ atTop (𝓝 0) →
        Tendsto (fun n => tensor G a m e B i j (k n) T (δ n)) atTop (𝓝 c) := by
  choose C H using fun l r => G.continuum_limit ha hm e
    (completeTest B i j l r) (frameUnit B 0) T hL
  refine ⟨∑ l,∑ r,C l r,?_⟩
  intro k hk δ hδ
  unfold tensor
  apply tendsto_finset_sum
  intro l _
  exact tendsto_finset_sum _ fun r _ => H l r k hk.soft hk.ne hk.axis δ hδ

theorem scalar_exists : ∃ c : ℂ, scalarTest G a m e T c := by
  obtain ⟨c,H⟩ := tensor_component G hm ha e hL basic 1 1
  exact ⟨c,H _ (test_soft _) (fun _ => 0) tendsto_const_nhds⟩

theorem continuum_transverse (hT : Isotropic T) {c : ℂ} (hc : scalarTest G a m e T c)
    (B : Motion) (i j : Fin 4) (hi : i≠0) (hj : j≠0) (k : ℕ → K)
    (hk : Approach (frameUnit B 0) k)
    (δ : ℕ → Fin t → K) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => tensor G a m e B i j (k n) T (δ n)) atTop
      (𝓝 ((wilsonTransverseEntry (frameUnit B i) (frameUnit B j)
        (frameUnit B 0).val:ℂ)*c)) := by
  obtain ⟨z,H⟩ := tensor_component G hm ha e hL B i j
  have hh := H _ (test_soft _) (fun _ => 0) tendsto_const_nhds
  unfold testRay at hh
  simp_rw [transverse_tensor G hm ha e hT B i j hi hj] at hh
  unfold scalarTest at hc
  have he := tendsto_nhds_unique hh (hc.const_mul _)
  rw [←he]
  exact H k hk δ hδ

end UV.HeatRotation