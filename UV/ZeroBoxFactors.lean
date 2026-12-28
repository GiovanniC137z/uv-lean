import UV.ZeroBoxGains
import UV.CTContinuumSew
import UV.ZeroBoxFixed

/-! All endpoint marks are kept with their own source and target, even on a self-edge. On the nonharmonic grid the entire product of soft gains costs at worst a known power of the mesh. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable {v a δ : ℝ} (g : GradedGaugeCutoff v) (L : E → CTPhoton)
  (hv : 0<v) (ha : 0<a)

def gains (q : E → V) :=
  ∏ i,soft (L i) (G.openEnd (G.src i)) (q i) false *
    soft (L i) (G.openEnd (G.dst i)) (q i) true

def direct (a : ℝ) (q : E → V) :=
  ∏ i,(L i).bare (q i) *
    (unscaledMark (L i) g a (G.openEnd (G.src i)) (q i) false *
      unscaledMark (L i) g a (G.openEnd (G.dst i)) (q i) true)

omit [DecidableEq E] in
theorem combined_eq (q : E → V) :
    G.combined g a L q = gains G L q * direct G g L a q := by
  unfold combined gains direct
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [CTPhoton.value_eq,soft_factor,soft_factor]
  ring

omit [DecidableEq E] in
theorem direct_zero (q : E → V) (i : E) (h : point (q i)=0) :
    direct G g L a q = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have he : ‖(orderedPhotonChart (q i)).2‖=0 := norm_eq_zero.mpr h
  simp [CTPhoton.bare,he]

omit [DecidableEq E] in
theorem gains_cont : Continuous (gains G L) :=
  continuous_finset_prod _ fun i _ =>
    ((soft_cont (L i) _ false).comp (continuous_apply i)).mul
      ((soft_cont (L i) _ true).comp (continuous_apply i))

omit [DecidableEq E] in
theorem gains_pos {q : E → V} (h : ∀ i,point (q i)≠0) : 0<gains G L q := by
  apply Finset.prod_pos
  intro i _
  have hi := lt_min zero_lt_one (norm_pos_iff.mpr (h i))
  exact mul_pos (hi.trans_le (soft_lower ..)) (hi.trans_le (soft_lower ..))

omit [DecidableEq E] in
theorem gains_grid {d : ℝ} (hd : 0<d) (hd' : d≤1) {q : E → V}
    (h : ∀ i,Grid d (point (q i))) (h' : ∀ i,point (q i)≠0) :
    d^(2*Fintype.card E) ≤ gains G L q := by
  rw [pow_mul,←Finset.card_univ,←Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) ?_
  intro i _
  rw [sq]
  have hi := le_min hd' ((h i).gap hd (h' i))
  exact mul_le_mul (hi.trans (soft_lower ..)) (hi.trans (soft_lower ..))
    hd.le (hd.le.trans (hi.trans (soft_lower ..)))

end UV.BoxLimit