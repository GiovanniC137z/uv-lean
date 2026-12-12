import UV.CommonSinkCharts
import UV.HeatLinkSoftNovClosed

/-! Split a transverse propagator between its two endpoints. Both open
and closed half-lines have an integrable square on a chord. Only a
closed half-line may pay for a constrained tree momentum. -/
noncomputable section
open MeasureTheory Real UV.HeatLinkMarks UV.SectorPlane
namespace UV.CommonSink
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}

def leg (a : ℝ) (v : Option (Fin n)) (p : OSFourSpace) : ℝ :=
  if v = none then exp (-(a*‖p‖)) else softLeg a p

theorem leg_nonneg (a : ℝ) (v : Option (Fin n)) (p : OSFourSpace) : 0 ≤ leg a v p := by
  unfold leg softLeg
  split <;> positivity

variable {s d : E → Option (Fin n)} (B D : WilsonIncidenceBasis (Row s d))

omit [Fintype E] in
private theorem half {a : ℝ} (ha : 0<a) (v : Option (Fin n)) (p : OSFourSpace)
    (i : E) (h : i ∈ B.tree → v ≠ none) : (leg a v p / ‖p‖)^2 ≤ cap B a i p := by
  by_cases hp : p = 0
  · subst p; simpa using cap_nonneg B a i 0
  have hn := norm_pos_iff.mpr hp
  unfold cap
  split
  next hi =>
    have hl : leg a v p ≤ ‖p‖ := by rw [leg,if_neg (h hi)]; exact softLeg_le_norm ha p
    exact pow_le_one₀ (div_nonneg (leg_nonneg ..) hn.le) (div_le_one_of_le₀ hl hn.le)
  next =>
    have hl : leg a v p ≤ exp (-(a*‖p‖)) := by
      unfold leg softLeg
      split
      · exact le_rfl
      exact mul_le_of_le_one_right (exp_pos _).le (min_le_left ..)
    rw [div_pow]
    apply le_add_of_nonneg_of_le (exp_pos _).le
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [show -(2*a*‖p‖) = -(a*‖p‖) + -(a*‖p‖) by ring,exp_add,←sq]
    exact pow_le_pow_left₀ (leg_nonneg ..) hl _

omit [Fintype E] [DecidableEq E] in
private theorem touches (i : E) (h : i ∈ B.tree) : s i ≠ none ∨ d i ≠ none := by
  by_contra! he
  have hn := B.basis.ne_zero ⟨i,h⟩
  rw [B.edge_eq] at hn
  apply hn
  ext k
  simp [Row,groundedNetworkIncidence,he.1,he.2]

def cost (s d : E → Option (Fin n)) (a : ℝ) (u v : E → UnitVector OSFourSpace)
    (q : E → OSFourSpace) (i : E) :=
  |barePhoton (u i) (v i) (q i)| * leg a (s i) (q i) * leg a (d i) (q i)

omit [Fintype E] [DecidableEq E] in
theorem cost_nonneg (a : ℝ) (u v : E → UnitVector OSFourSpace) (q : E → OSFourSpace) (i : E) :
    0 ≤ cost s d a u v q i :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (leg_nonneg ..)) (leg_nonneg ..)

omit [Fintype E] in
theorem edge_square (h : ∀ i, i ∈ B.tree → i ∈ D.tree → i ∈ internal s d)
    {a : ℝ} (ha : 0<a) (u v : E → UnitVector OSFourSpace) (q : E → OSFourSpace) (i : E) :
    cost s d a u v q i ^ 2 ≤ cap B a i (q i) * cap D a i (q i) := by
  have alloc : ((i ∈ B.tree → s i ≠ none) ∧ (i ∈ D.tree → d i ≠ none)) ∨
      ((i ∈ B.tree → d i ≠ none) ∧ (i ∈ D.tree → s i ≠ none)) := by
    have hx : i ∈ B.tree → i ∈ D.tree → s i ≠ none ∧ d i ≠ none := h i
    have hb := touches B i
    have hd := touches D i
    tauto
  have eq : cost s d a u v q i =
      |wilsonTransverseEntry (u i) (v i) (q i)| *
      ((leg a (s i) (q i) / ‖q i‖) * (leg a (d i) (q i) / ‖q i‖)) := by
    rw [cost,barePhoton,abs_div,abs_of_nonneg (sq_nonneg ‖q i‖),div_mul_div_comm,←sq]
    ring
  rw [eq,mul_pow,mul_pow]
  apply le_trans (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (pow_le_one₀ (abs_nonneg _) (wilson_transverse_entry_bound ..)))
  rcases alloc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact mul_le_mul (half B ha _ _ i h₁) (half D ha _ _ i h₂) (sq_nonneg _) (cap_nonneg ..)
  · rw [mul_comm]
    exact mul_le_mul (half B ha _ _ i h₁) (half D ha _ _ i h₂) (sq_nonneg _) (cap_nonneg ..)

theorem majorant (R : WilsonIncidenceBasis (Row s d))
    (h : ∀ i, i ∈ B.tree → i ∈ D.tree → i ∈ internal s d)
    (b : Fin n → OSFourSpace) {a : ℝ} (ha : 0<a) (u v : E → UnitVector OSFourSpace) :
    ∃ f : Chart R → ℝ, Integrable f ∧ ∀ z, (∏ i, cost s d a u v (R.flow b z) i) ≤ f z := by
  refine ⟨_,(cap_integrable R B b ha).add (cap_integrable R D b ha),fun z => ?_⟩
  have H := Finset.prod_le_prod (s:=Finset.univ) (fun _ _ => sq_nonneg _)
    (fun i _ => edge_square B D h ha u v (R.flow b z) i)
  rw [Finset.prod_pow,Finset.prod_mul_distrib] at H
  simp only [Pi.add_apply]
  have arith (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (he : x^2 ≤ y*z) : x ≤ y+z := by
    nlinarith [sq_nonneg (y-z)]
  exact arith _ _ _ (Finset.prod_nonneg fun _ _ => cap_nonneg ..)
    (Finset.prod_nonneg fun _ _ => cap_nonneg ..) H
end UV.CommonSink
