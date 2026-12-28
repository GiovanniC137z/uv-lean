import UV.ZeroBoxFixed
import UV.ZeroBoxFreeGrid

/-! The two-tree estimate on the augmented graph applies to all rounded transfers, including exceptional lattice values. The auxiliary star lines cost one each. -/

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
variable (D : WilsonIncidenceBasis G.augmented.Row)

def packetLine (x : G.Free R) := photon G R g L a (G.injection x.1) x.2

include hv ha in
theorem packetLine_meas : Measurable (packetLine G R g L (a:=a)) :=
  (G.free R (CTPhoton.packet_input g L hv ha)).1

include hv in
theorem packetLine_cont {z : ℕ → G.Free R} {y : G.Free R} (hy : Tendsto z atTop (𝓝 y))
    (h : ∀ i,point (G.liftFlow R y i)≠0) :
    Tendsto (fun i => packetLine G R g L (z i) (a:=a)) atTop
      (𝓝 (packetLine G R g L y (a:=a))) :=
  photon_cont G R g L hv (((injection_cont G).tendsto _).comp ((continuous_fst.tendsto y).comp hy))
    ((continuous_snd.tendsto y).comp hy)
    (fun e => h (Sum.inl e))

include hv ha D in
theorem free_paired (x : G.Free R) :
    ‖packetLine G R g L x (a:=a)‖ ≤
      2*chartSum G.augmented.Row (W v a) (max 1 (K v a 1)) (G.liftFlow R x) := by
  let M := max 1 (K v a 1)
  let F := fun i => (L i).value g a
  have hm : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have H : G.augmented.Budget G.starEdges (G.enlargedLine F) 1 (W v a) M := by
    intro e he q i j a' b
    cases e with
    | inr x => exact (he ⟨x,rfl⟩).elim
    | inl e =>
      have h₁ := budget_at g hv ha zero_lt_one (L e) (G.openEnd (G.src e))
        (G.openEnd (G.dst e)) q i j a' b
      apply h₁.trans
      have hn (u : Bool) : 0 ≤ (if u then K v a 1 else W v a q) := by
        split
        · exact K_nn _ _ _
        · exact W_nn _ _ _
      have hl (u : Bool) : (if u then K v a 1 else W v a q) ≤
          (if u then M else W v a q) := by
        split
        · exact le_max_right _ _
        · exact le_rfl
      exact mul_le_mul (hl i) (hl j) (hn j) ((hn i).trans (hl i))
  have aux : ∀ i ∈ G.starEdges, ∀ x, |G.enlargedLine F i x| ≤ M := by
    rintro _ ⟨i,rfl⟩ _
    simp [M,enlargedLine]
  have hf := paired_cost D (G.liftFlow R x) (G.star_good _ _) G.star_independent
    H (W_nn v a) hm aux
  unfold packetLine photon weight
  rw [Complex.norm_real]
  simpa only [Fintype.prod_sum_type,liftFlow,enlargedLine,Sum.elim_inl,Sum.elim_inr,
    Finset.prod_const_one,mul_one,F,M] using hf

include hv ha in
theorem free_sampled {d : ℝ} (hd : 0<d) (hd' : d≤1)
    (x : G.Free R) (hn : ∀ i,point (G.liftFlow R x i)≠0) :
    ‖packetLine G R g L (cell G R d x) (a:=a)‖ ≤
      freeMajor G R v a (max 1 (K v a 1)) (freeCost G R D) x := by
  refine (free_paired G R g L hv ha D _).trans (mul_le_mul_of_nonneg_left
    (chart_compare (A:=G.augmented.Row) v (max 1 (K v a 1)) (freeCost G R D)
      (zero_le_one.trans (le_max_left _ _)) ?_) (by norm_num))
  intro i
  rw [enlarged,W,W,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cell_weight G R D hd hd' ha x i (hn i)) (sq_nonneg _)

end UV.BoxLimit