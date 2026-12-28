import UV.ZeroSlotSigns

/-! At each fixed nonexceptional internal flow the full divided density has a well-defined directional limit. This identifies a single target for all sequences with the same limiting unit vector. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.EuclideanLattice
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft

set_option maxHeartbeats 1400000
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V]
variable (G : HeatSewing h t V (Fin 2)) {a m d : ℝ}

open UV.DoubleSoft

def prefactor (a e : ℝ) (q : Flow h t) (p : Q 2) :=
  ∏ v, ((e^G.r v * ((2*π)^4)⁻¹ * ∏ j,exp (-(a*‖G.momenta v q p j‖)) : ℝ):ℂ)

theorem prefactor_cont (a e : ℝ) (q : Flow h t) :
    Continuous (G.prefactor a e q) := by
  have hu (v : V) (j : Fin (G.r v)) : Continuous (fun p => G.momenta v q p j) := by
    simp only [momenta,Function.comp_apply]
    cases G.chart v j with
    | inl i => exact continuous_const
    | inr i => exact continuous_apply i.val
  unfold prefactor
  apply continuous_finset_prod
  intro v _
  apply Complex.continuous_ofReal.comp
  refine continuous_const.mul (continuous_finset_prod _ fun i _ => ?_)
  exact Real.continuous_exp.comp ((continuous_const.mul (hu v i).norm).neg)

theorem fixed_density (ha : 0<a) (hm : 0<m) (e : ℝ) (U : Tests h t (Fin 2))
    (q : Flow h t) (u : UnitVector K) :
    ∃ z : ℂ, ∀ (k : ℕ → K), Tendsto k atTop (𝓝 0) →
      (∀ n,k n≠0) → Tendsto (fun n => ‖k n‖⁻¹ • k n) atTop (𝓝 u.val) →
      Tendsto (fun n => G.density a m e U ![k n,-k n] q/(‖k n‖:ℂ)^2) atTop (𝓝 z) := by
  obtain ⟨z,H⟩ := raw_limit G ha hm U q u
  let P := ∏ i,(barePhoton (U.left i) (U.right i) (q i) : ℂ)
  refine ⟨(P*G.prefactor a e q 0)*z,?_⟩
  intro k hk hn hv
  have hp : Tendsto (fun n => (![k n,-k n] : Q 2)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact hk
    · simpa using hk.neg
  have ht := ((tendsto_const_nhds (x:=P)).mul
    ((G.prefactor_cont a e q).continuousAt.tendsto.comp hp)).mul (H k hk hn hv)
  apply ht.congr
  intro n
  simp only [Function.comp_apply,density,heatLogVertex,Finset.prod_mul_distrib,prefactor,
    raw,loopMatrix,P]
  ring

open private routed_limit proper_limit from UV.SoftTorusPhotonLimit

theorem ae_density (ha : 0<a) (hm : 0<m) (e : ℝ) (U : Tests h t (Fin 2))
    (u : UnitVector K) (L : Fin t → Chord h →L[ℝ] K) (hL : ∀ i,L i ≠ 0) :
    ∃ W : Chord h → ℂ, ∀ (k : ℕ → K), Tendsto k atTop (𝓝 0) →
      (∀ n,k n≠0) → Tendsto (fun n => ‖k n‖⁻¹ • k n) atTop (𝓝 u.val) →
      ∀ δ : ℕ → Fin t → K,Tendsto δ atTop (𝓝 0) →
        ∀ᵐ z ∂volume,Tendsto (fun n => G.divided a m e U (k n) (route L (δ n)) z)
          atTop (𝓝 (W z)) := by
  choose W H using fun z => G.fixed_density ha hm e U (flow (route L 0) z) u
  refine ⟨W,?_⟩
  intro k hk hn hv δ hδ
  filter_upwards [proper_limit L hL] with z hz
  have he := G.divided_graph_tracking ha hm e U k hk _ _ _
    (routed_limit L hδ (tendsto_const_nhds (x:=z))) tendsto_const_nhds hz
  simp only [sub_div] at he
  simpa only [sub_add_cancel,zero_add] using he.add (H z k hk hn hv)

end UV.HeatLinkMarks.HeatSewing