import UV.ZeroTorusTraces

/-! Pay for every bare internal denominator, then the external division. One extra finite difference leaves a vanishing power even at the first reciprocal mode. Harmonic photons contribute zero. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.EuclideanLattice
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft

set_option maxHeartbeats 1400000
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V]
variable (G : HeatSewing h t V (Fin 2)) {a m d : ℝ}

def torusDivided (a m e d : ℝ) (U : Tests h t (Fin 2)) (k : K)
    (tree : Fin t → Chord h → K) (first : ∀ v,Fin (G.r v)) (z : Chord h) :=
  photonPart U (flow tree z) * G.convention e * G.attenuate a (flow tree z) ![k,-k] *
    (∏ v,G.gridBlock a m d U (flow tree z) ![k,-k] first v) / (‖k‖^2:ℂ)

theorem graph_replacement (ha : 0<a) (hm : 0<m) (e : ℝ)
    (first : ∀ v,Fin (G.r v)) :
    ∃ B : ℝ,0≤B ∧ ∀ (d : ℝ),0<d → d≤1 → ∀ (U : Tests h t (Fin 2))
      (k : K),d≤‖k‖ → ∀ (tree : Fin t → Chord h → K),G.Conserves ![k,-k] tree →
      ∀ z : Chord h, Separated d (flow tree z) →
        ‖G.torusDivided a m e d U k tree first z - G.divided a m e U k tree z‖ ≤
          B*d*env a z := by
  let I := 2*(h+t)
  obtain ⟨C,hC,H⟩ := G.uniform_blocks ha hm first (I+2+1)
  refine ⟨‖G.convention e‖ * C,by positivity,?_⟩
  intro d hd hu U k hk tree hc z hg
  have hp : 0<‖k‖ := hd.trans_le hk
  have ht : 0≤G.attenuate a (flow tree z) ![k,-k] :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (exp_pos _).le
  have henv : 0≤env a z := Finset.prod_nonneg fun _ _ => (exp_pos _).le
  have hn := G.light_bound ha tree ![k,-k] z
  rw [torusDivided,divided,G.normalized_density ha hm e U _ tree first hc z,
    ←sub_div,←mul_sub,norm_div,norm_pow,Complex.norm_real,norm_norm,
    div_le_iff₀ (by positivity),norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  refine (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_right (photon_gap hd U _ hg) (norm_nonneg _)) hn ht (by positivity))
    (H d hd hu U _ _) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = ‖G.convention e‖ * C * d * env a z * d^2 := by
      rw [pow_succ d (I+2),pow_add d I 2,show d^I=d^(2*(h+t)) from rfl]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hk 2) (by positivity)

end UV.HeatLinkMarks.HeatSewing