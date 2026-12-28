import UV.ZeroTorusSummation

/-! Torus-to-continuum comparison at nonzero reciprocal points. Physical lattice convolution is built into conservation and the integral routing of each tree flow. The continuum integral is evaluated at the moving external momentum. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.EuclideanLattice
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft

set_option maxHeartbeats 1400000
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V]
variable (G : HeatSewing h t V (Fin 2)) {a m d : ℝ}

theorem reciprocal_gap (hd : 0<d) (k : K) (hk : k ≠ 0) (hp : ∃ j, k = gridPoint d j) :
    d ≤ ‖k‖ := by
  obtain ⟨j,rfl⟩ := hp
  have hv : ∃ i,j i ≠ 0 := by
    by_contra! h
    apply hk
    ext i
    simp [gridPoint,h]
  obtain ⟨i,hi⟩ := hv
  have hu : 1≤|(j i:ℝ)| := by
    have him : (1:ℤ)≤|j i| := Int.add_one_le_of_lt (abs_pos.mpr hi)
    exact_mod_cast him
  refine le_trans ?_ (PiLp.norm_apply_le (gridPoint d j) i)
  change d≤‖d*(j i:ℝ)‖
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hd]
  exact le_mul_of_one_le_right hd.le hu

def torusSum (a m e d : ℝ) (U : Tests h t (Fin 2)) (k : K)
    (tree : Fin t → Chord h → K) (first : ∀ v,Fin (G.r v)) :=
  ∑' i : Modes h,(d^4)^h • G.torusDivided a m e d U k tree first (grid d i)

theorem grid_comparison (ha : 0<a) (hm : 0<m) (e : ℝ)
    (U : Tests h t (Fin 2)) (first : ∀ v,Fin (G.r v))
    (k : ℕ → K) (hk : Tendsto k atTop (𝓝 0))
    (d : ℕ → ℝ) (hd : ∀ n,0<d n) (hu : ∀ n,d n≤1) (mesh : Tendsto d atTop (𝓝 0))
    (L : Fin t → Chord h →L[ℝ] K) (hL : ∀ i,L i ≠ 0)
    (δ : ℕ → Fin t → K) (hδ : Tendsto δ atTop (𝓝 0))
    (hn : ∀ n,k n ≠ 0) (hp : ∀ n,∃ j, k n = gridPoint (d n) j)
    (hc : ∀ n,G.Conserves ![k n,-k n] (route L (δ n)))
    (hr : ∀ n (j : Modes h) i,∃ b, route L (δ n) i (grid (d n) j) = gridPoint (d n) b) :
    Tendsto (fun n => G.torusSum a m e (d n) U (k n) (route L (δ n)) first -
      ∫ z,G.divided a m e U (k n) (route L (δ n)) z) atTop (𝓝 0) := by
  let R (n : ℕ) := route L (δ n)
  have hs (n) (j : Modes h) : Separated (d n) (flow (R n) (grid (d n) j)) := by
    intro i
    by_cases hz : flow (R n) (grid (d n) j) i = 0
    · exact Or.inl hz
    apply Or.inr
    refine reciprocal_gap (hd n) _ hz ?_
    cases i with
    | inl i => exact ⟨j i,rfl⟩
    | inr i => exact hr n j i
  let F (n : ℕ) := G.divided a m e U (k n) (R n)
  let P (n) := ∑' j : Modes h, ((d n)^4)^h • F n (grid (d n) j)
  obtain ⟨B,_,H⟩ := G.sampled_error ha hm e U first
  have h : Tendsto (fun n => G.torusSum a m e (d n) U (k n) (R n) first - P n)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (H _ (hd n) (hu n) _
      (reciprocal_gap (hd n) _ (hn n) (hp n)) _ (hc n) (hs n)).2) ?_
    simpa using mesh.const_mul B
  have h' : Tendsto (fun n => P n - ∫ z,F n z) atTop (𝓝 0) :=
    G.divided_continuum_grid_error ha hm e U k hk d hd hu mesh L hL δ hδ
  simpa only [zero_add,sub_add_sub_cancel] using h.add h'

end UV.HeatLinkMarks.HeatSewing