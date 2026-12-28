import UV.ZeroContinuumDensity

/-! Dominated convergence for arbitrary turning soft momenta. Every affine offset tends to zero and the linear part of each tree flow is nonzero, as for a proper graph. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.EuclideanLattice
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft

set_option maxHeartbeats 1400000
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V]
variable (G : HeatSewing h t V (Fin 2)) {a m d : ℝ}

def continuumDivided (a m e : ℝ) (U : Tests h t (Fin 2)) (k : K)
    (L : Fin t → Chord h →L[ℝ] K) (δ : Fin t → K) :=
  ∫ z,G.divided a m e U k (route L δ) z

theorem divided_measurable (ha : 0<a) (hm : 0<m) (e : ℝ)
    (U : Tests h t (Fin 2)) (k : K) (L : Fin t → Chord h →L[ℝ] K) (δ : Fin t → K) :
    Measurable (G.divided a m e U k (route L δ)) := by
    have ht (i) : Measurable (route L δ i) := (L i).continuous.measurable.add_const _
    have hq (i) : Measurable (fun z => flow (route L δ) z i) := by
      cases i with
      | inl i => exact measurable_pi_apply i
      | inr i => exact ht i
    apply Measurable.div_const
    apply Measurable.mul
    · exact Finset.measurable_prod _ (fun i _ => Complex.continuous_ofReal.measurable.comp
        (((wilson_transverse_entry_measurable (U.left i) (U.right i)).comp (hq i)).div ((hq i).norm.pow_const 2)))
    · exact Finset.measurable_prod _ (fun v _ => G.measurable_vertex ha hm e U _ _ ht v)

theorem continuum_limit (ha : 0<a) (hm : 0<m) (e : ℝ)
    (U : Tests h t (Fin 2)) (u : UnitVector K)
    (L : Fin t → Chord h →L[ℝ] K) (hL : ∀ i,L i ≠ 0) :
    ∃ c : ℂ, ∀ (k : ℕ → K), Tendsto k atTop (𝓝 0) →
      (∀ n,k n≠0) → Tendsto (fun n => ‖k n‖⁻¹ • k n) atTop (𝓝 u.val) →
      ∀ δ : ℕ → Fin t → K,Tendsto δ atTop (𝓝 0) →
        Tendsto (fun n => G.continuumDivided a m e U (k n) L (δ n)) atTop (𝓝 c) := by
  obtain ⟨W,H⟩ := G.ae_density ha hm e U u L hL
  obtain ⟨B,_,hb⟩ := G.divided_envelope ha hm e
  refine ⟨∫ z,W z,?_⟩
  intro k hk hn hv δ hδ
  exact tendsto_integral_of_dominated_convergence _ (F:=fun n =>
    G.divided a m e U (k n) (route L (δ n)))
    (fun n => (G.divided_measurable ha hm e U (k n) L (δ n)).aestronglyMeasurable)
    ((env_int h ha).const_mul B) (fun n => ae_of_all _ (hb U _ _)) (H k hk hn hv δ hδ)

end UV.HeatLinkMarks.HeatSewing