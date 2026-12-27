import UV.ZeroMarkedWords
import UV.ZeroRayEnvelope

/-! The spin factor of the ordered four-probe trace. A source subset
fixes the incoming loop shift. A block of s marks is a single contact
with s independent path fractions. -/

noncomputable section
open MeasureTheory Finset UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft
open scoped Matrix.Norms.L2Operator
namespace UV.MarkedRay

open private block_widths_param from UV.HeatLinkGraphDepth

local instance markMeasurable : MeasurableSpace DiracMatrix := borel _
local instance markBorel : BorelSpace DiracMatrix := ⟨rfl⟩

set_option maxHeartbeats 1000000

abbrev Probes := Fin 4 → ConeUnitDirection
abbrev Transfers := Fin 4 → OSFourSpace

def vertex (u : Probes) (p : Transfers) (i s : Slots) (h : s.Nonempty) :
    Vertex (s.card - 1) :=
  let e := s.orderEmbOfFin (show s.card = s.card - 1 + 1 by
    have := card_pos.mpr h
    omega)
  ⟨fun j => lockedUnit (u (e j)), fun j => p (e j), ∑ l ∈ i, p l⟩

def blocks (m σ : ℝ) (u : Probes) (p : Transfers) (k : OSFourSpace) : Step :=
  fun i s => if h : s.Nonempty then
    (vertex u p i s h).blockAtWidths m 0 σ k else 0

theorem fourth_kernel_measurable {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (α : ℝ) (u : Probes) (p : Transfers) (k : OSFourSpace) :
    Measurable (fun r => fourth (blocks m (softDepthWidth κ α r) u p k)) := by
  apply fourth_measurable
  intro i s
  by_cases h : s.Nonempty
  · simp only [blocks,dif_pos h]
    exact block_widths_param _ hm measurable_const
      (show Measurable (softDepthWidth κ α) by unfold softDepthWidth softDepthWidthSq; fun_prop)
      (fun r => Real.sqrt_pos.mpr (softDepthWidthSq_pos hκ r)) k
  · simp only [blocks,dif_neg h]
    exact measurable_const

theorem transfer_bound (u : Probes) (p : Transfers) {P : ℝ} (hP : 1 ≤ P)
    (hp : ∀ j, ‖p j‖ ≤ 4 * P) (i s : Slots) (h : s.Nonempty) :
    (vertex u p i s h).transferSize ≤ 33 * P := by
  have hp0 := zero_le_one.trans hP
  have hi : (i.card : ℝ) ≤ 4 := by
    exact_mod_cast (show i.card ≤ 4 by simpa using card_le_univ i)
  have hs : ((s.card - 1 + 1 : ℕ) : ℝ) ≤ 4 := by
    have h4 : s.card ≤ 4 := by simpa using card_le_univ s
    exact_mod_cast (show s.card - 1 + 1 ≤ 4 by omega)
  have ha : ‖∑ j ∈ i, p j‖ ≤ 16 * P := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (s := i) (fun j _ => hp j)).trans
    rw [sum_const, nsmul_eq_mul]
    nlinarith
  have hb : (∑ j, ‖(vertex u p i s h).transfers j‖) ≤ 16 * P := by
    have hq (j) : ‖(vertex u p i s h).transfers j‖ ≤ 4 * P := hp _
    apply (sum_le_sum (fun j _ => hq j)).trans
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  rw [Vertex.transferSize]
  change 1 + ‖∑ j ∈ i, p j‖ + _ ≤ _
  linarith

theorem uniform_block_card {κ α m : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : Probes) (p : Transfers) (P : ℝ), 1 ≤ P →
      (∀ j, ‖p j‖ ≤ 4 * P) → ∀ (r : Depth) (k : OSFourSpace) (i s : Slots),
      ‖blocks m (softDepthWidth κ α r) u p k i s‖ ≤
        C * P ^ 6 * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k := by
  choose A ha H using fun s : Slots => block_packet hκ hα hm hN (s.card - 1)
  let B := ∑ s, A s
  have hB : 0 ≤ B := sum_nonneg fun i _ => ha i
  refine ⟨1 + B * 33 ^ 6, le_add_of_nonneg_right (by positivity), ?_⟩
  intro u p P hP hp r k i s
  have h0 := zero_le_one.trans hP
  have hr := r.property.1
  have hw : 0 ≤ normalPacketWeight k := by unfold normalPacketWeight; positivity
  by_cases h : s.Nonempty
  · let w := vertex u p i s h
    have hs : 0 ≤ w.transferSize := by unfold Vertex.transferSize; positivity
    have hst : w.transferSize ≤ 33 * P := transfer_bound u p hP hp i s h
    have hA : A s ≤ B := single_le_sum (f := A) (fun i _ => ha i) (mem_univ s)
    rw [blocks, dif_pos h]
    apply (H s w r k).trans
    calc
      _ ≤ B * (33 * P) ^ 6 * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k := by gcongr
      _ = B * 33 ^ 6 * P ^ 6 * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one
  · rw [blocks,dif_neg h,norm_zero]
    positivity

theorem fourth_kernel_bound {κ α m : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Probes) (p : Transfers) (P : ℝ), 1 ≤ P →
      (∀ j, ‖p j‖ ≤ 4 * P) → ∀ (r : Depth) (k : OSFourSpace),
      |fourth (blocks m (softDepthWidth κ α r) u p k)| ≤
        C * ((r : ℝ)⁻¹) ^ (N * 4) * P ^ 24 * normalPacketWeight k := by
  obtain ⟨A,hA,H⟩ := uniform_block_card hκ hα hm hN
  refine ⟨walkBudget * A ^ 4, mul_nonneg walkBudget_nonneg (by positivity), ?_⟩
  intro u p P hP hp r k
  have hr : 1 ≤ (r : ℝ)⁻¹ := (one_le_inv₀ r.property.1).mpr r.property.2.le
  have hD : 1 ≤ A * P ^ 6 * ((r : ℝ)⁻¹) ^ N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA
      (one_le_pow₀ hP)) (one_le_pow₀ hr)
  have hw : 0 ≤ normalPacketWeight k := by unfold normalPacketWeight; positivity
  have hw1 : normalPacketWeight k ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  exact (fourth_bound _ hD hw hw1 (H u p P hP hp r k)).trans_eq (by rw [pow_mul]; ring)

end UV.MarkedRay
