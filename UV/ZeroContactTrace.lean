import UV.ZeroRealContacts
import UV.ZeroWickSums

/-! The ordered-partition identity after the infinite charged loop
sum. Every individual contact word is absolutely summable. The real
trace agrees with its full complex value on each conserved word. -/

noncomputable section
open MeasureTheory Real UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator
namespace UV.MarkedRay

set_option maxHeartbeats 1500000

def rawWord (m σ : ℝ) (u : Probes) (p : Transfers) (k : OSFourSpace) (w : List Slots) :=
  (walk (outgoingWord (routedInverse m p k) (bareContact σ u p k)) ∅ w).trace

theorem raw_trace {m : ℝ} (hm : 0 < m) (σ : ℝ) (u : Probes) (p : Transfers)
    (hp : ∑ j, p j = 0) (k : OSFourSpace) {w : List Slots} {a : ℕ}
    (hw : w ∈ orderedMarkedPartitions a) :
    rawWord m σ u p k w = (realTrace (walk (blocks m σ u p k) ∅ w) : ℂ) := by
  have hr : routedInverse m p k (finishAt ∅ w) = routedInverse m p k ∅ := by
    rw [marked_closed hw]
    simp [routedInverse,hp]
  rw [rawWord,← slide_trace _ _ _ _ hr, real_ordered_trace hm,incoming_blocks]

variable {κ α m R : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m) (hR : 1 ≤ R)
  (r : Depth) (u : Probes) (p : Transfers) (hp : ∑ j, p j = 0)

include hκ hα hm hR hp in
theorem raw_summable {w : List Slots} {a : ℕ} (hw : w ∈ orderedMarkedPartitions (a+1)) :
    Summable (fun k : TorusMode =>
      rawWord m (softDepthWidth κ α r) u p (boxMomentum R⁻¹ k) w) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4*α)
  obtain ⟨A,hA,H⟩ := uniform_block_card hκ hα hm hN.le
  let P := 1 + ∑ j, ‖p j‖
  have hP : 1 ≤ P := le_add_of_nonneg_right (by positivity)
  have hq (j) : ‖p j‖ ≤ 4 * P := by
    have hj := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖p j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    unfold P
    linarith [norm_nonneg (p j)]
  let D := A * P ^ 6 * ((r:ℝ)⁻¹) ^ N
  have hr : 1 ≤ (r:ℝ)⁻¹ := (one_le_inv₀ r.property.1).mpr r.property.2.le
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hP)) (one_le_pow₀ hr)
  have hne : w ≠ [] := by
    have he := ((orderedMarkedPartitions_iff _ _).mp hw).1
    intro he'
    simp [he'] at he
  obtain ⟨_,_,L⟩ := packet_per_volume
  have hS := (L R⁻¹ (inv_pos.mpr (zero_lt_one.trans_le hR)) (inv_le_one_of_one_le₀ hR)).1
  apply (hS.mul_left (‖realTrace‖ * D ^ w.length)).of_norm_bounded
  intro k
  have h0 : 0 ≤ normalPacketWeight (boxMomentum R⁻¹ k) := by unfold normalPacketWeight; positivity
  have h1 : normalPacketWeight (boxMomentum R⁻¹ k) ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  rw [raw_trace hm _ _ _ hp _ hw, Complex.norm_real,mul_assoc]
  exact (realTrace.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((walk_bound _ hD h0 h1 (H u p P hP hq r (boxMomentum R⁻¹ k)) w ∅).2 hne)
    (norm_nonneg realTrace))

theorem sum_words {I : Type} (f : I → List Slots → ℝ) (l : List (List Slots))
    (h : ∀ w ∈ l, Summable (fun k => f k w)) :
    HasSum (fun k => (l.map (f k)).sum) (l.map fun w => ∑' k, f k w).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact hasSum_zero
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h w (by simp)).hasSum.add (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

def readouts (z : ℝ) (r : Depth) (p : Transfers) :=
  z^4 * ∏ i, exp (-((r:ℝ) * ‖p i‖))

def fourthVertex (n : ℕ) (κ α m z R : ℝ) (r : Depth) (u : Probes) (p : Transfers) :=
  readouts z r p / boxVol R *
    ∑' k : TorusMode, positionLog n m (softDepthWidth κ α r) u p (boxMomentum R⁻¹ k)

include hκ hα hm hR hp in
theorem fourth_vertex {n : ℕ} (hn : 4 ≤ n) (z : ℝ) :
    fourthVertex n κ α m z R r u p =
      readouts z r p / boxVol R *
        ∑ a : Fin 4, (-1 : ℝ)^a.val / (a.val+1) *
          ((orderedMarkedPartitions (a.val+1)).map fun w =>
            ∑' k : TorusMode, (rawWord m (softDepthWidth κ α r) u p (boxMomentum R⁻¹ k) w).re).sum := by
  let f := fun k w => (rawWord m (softDepthWidth κ α r) u p (boxMomentum R⁻¹ k) w).re
  have hs (a : Fin 4) := sum_words f (orderedMarkedPartitions (a.val+1))
    (fun w hw => (Complex.reCLM.hasSum (raw_summable hκ hα hm hR r u p hp hw).hasSum).summable)
  have hσ : 0 < softDepthWidth κ α r := sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  unfold fourthVertex
  simp_rw [physical_marked_log hn hσ m u p hp]
  exact congrArg (fun t => readouts z r p / boxVol R * t)
    (hasSum_sum (s := Finset.univ) (fun a _ => (hs a).mul_left
      ((-1:ℝ)^a.val / (a.val+1)))).tsum_eq

end UV.MarkedRay