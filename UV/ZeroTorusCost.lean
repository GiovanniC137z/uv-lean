import UV.SoftTorusPhotonLimit
import UV.HeatLinkLogSewing

/-! Count both ends of every edge, including self loops. The only inverse powers of the grid spacing come from the bare photons and the two soft powers divided out. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.EuclideanLattice
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft

set_option maxHeartbeats 1400000
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V]
variable (G : HeatSewing h t V (Fin 2)) {a m d : ℝ}

def light (a : ℝ) (p : K) := exp (-(a*‖p‖))

theorem light_le (ha : 0<a) (p : K) : light a p ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (norm_nonneg _)))

omit [Fintype V] in
theorem light_product (v : V) (a : ℝ) (q : Flow h t) (p : Fin 2→K) :
    (∏ i, light a (G.momenta v q p i)) =
      (∏ i with G.src i=v,light a (q i)) * (∏ i with G.dst i=v,light a (q i)) *
      ∏ x with G.ext x=v,light a (p x) := by
  have hn (w : K) : light a (-w) = light a w := by simp [light]
  have hh := (G.chart v).prod_comp (fun j => light a (G.incident v q p j))
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at hh
  refine hh.trans ?_
  simp only [incident,Sum.elim_inl,Sum.elim_inr,hn]
  rw [Finset.prod_coe_sort _ (fun i => light a (q i)),
    Finset.prod_coe_sort _ (fun i => light a (q i)),
    Finset.prod_coe_sort _ (fun i => light a (p i))]

theorem light_bound (ha : 0<a) (tree : Fin t → Chord h → K) (p : Fin 2 → K)
    (z : Chord h) :
    (∏ v, ∏ i, light a (G.momenta v (flow tree z) p i)) ≤ env a z := by
  simp only [light_product,Finset.prod_mul_distrib,Finset.prod_fiberwise]
  have hl : (∏ x,light a (p x)) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => (exp_pos _).le) (fun _ _ => light_le ha _)
  have ht : (∏ i, light a (tree i z)) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => (exp_pos _).le) (fun _ _ => light_le ha _)
  have hp : 0≤∏ i,light a (flow tree z i) := Finset.prod_nonneg fun _ _ => (exp_pos _).le
  have hc : 0≤∏ i,light a (z i) := Finset.prod_nonneg fun _ _ => (exp_pos _).le
  apply (mul_le_of_le_one_right (mul_nonneg hp hp) hl).trans
  have hq : (∏ i, light a (flow tree z i)) ≤ ∏ i,light a (z i) := by
    rw [Fintype.prod_sum_type]
    exact mul_le_of_le_one_right hc ht
  refine (mul_le_mul hq hq hp hc).trans_eq ?_
  rw [←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by unfold light; rw [←exp_add]; congr 1; ring

def Separated (d : ℝ) (q : Flow h t) := ∀ i,q i=0 ∨ d≤‖q i‖

def photonPart (U : Tests h t (Fin 2)) (q : Flow h t) :=
   ∏ i,(barePhoton (U.left i) (U.right i) (q i) : ℂ)

theorem photon_gap (hd : 0<d) (U : Tests h t (Fin 2)) (q : Flow h t)
    (hq : Separated d q) :
    ‖photonPart U q‖ ≤ (d^(2*(h+t)))⁻¹ := by
  have he (i) : |barePhoton (U.left i) (U.right i) (q i)| ≤ (d^2)⁻¹ := by
    rcases hq i with hz|hz
    · rw [hz,barePhoton,norm_zero,zero_pow (by decide : 2≠0),div_zero,abs_zero]
      positivity
    rw [barePhoton,abs_div,abs_of_nonneg (sq_nonneg ‖q i‖),div_eq_mul_inv]
    apply (mul_le_of_le_one_left (by positivity) (wilson_transverse_entry_bound _ _ _)).trans
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hz 2)
  rw [photonPart,norm_prod]
  simp only [Complex.norm_real,Real.norm_eq_abs]
  refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => he i)).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    inv_pow,←pow_mul]

end UV.HeatLinkMarks.HeatSewing