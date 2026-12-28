import UV.PairDiracData
import UV.PairDiracChords

/-! At each incidence a closed vertex supplies its signed length
while an open vertex has no such factor. This identity is taken
on the complete density before applying the estimates. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E X δ : Type} [Fintype E] [Fintype X] [Fintype δ]
    (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) (L : ℝ) (a b : E → Direction)

def gain (c : Bool) (r : ℝ) : ℝ := if c then r else 1
def ends (c : Leg E X → Bool) (e : E) (q : OSFourSpace) :=
  gain (c (.inr (e,false))) ‖q‖ * gain (c (.inr (e,true))) ‖q‖
def residual (c : Leg E X → Bool) (P : OSFourSpace → ℝ) (e : E) (q : OSFourSpace) : ℂ :=
  ↑(ends c e q)*↑(P q)
def outside (c : Leg E X → Bool) (x : Data X) :=
  ∏ i,gain (c (.inl i)) (lengthAt x i)

theorem collect_gains (c : Leg E X → Bool) (x : Data X) (q : E → OSFourSpace) :
    (∏ l,gain (c l) (lengthAt (sockets a b x q) l)) =
      outside c x * ∏ e,ends c e (q e) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  simp only [outside,ends,sockets,lengthAt,Sum.elim_inl,Sum.elim_inr,mul_comm]

omit [Fintype E] [Fintype X] in
theorem residual_bound (c : Leg E X → Bool) {P : OSFourSpace → ℝ} {C : ℝ}
    (h : IRBound P C) (e : E) (q : OSFourSpace) : ‖residual c P e q‖≤C := by
  have h₁ (d : Bool) : |gain d ‖q‖| ≤ 1+‖q‖ := by
    cases d <;> simp [gain] <;> linarith [norm_nonneg q]
  rw [residual,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,ends,abs_mul,mul_comm _ |P q|]
  apply le_trans _ (h.2.2 q)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (abs_nonneg _) (by positivity))
    (abs_nonneg _)

omit [Fintype E] [Fintype X] in
theorem residual_meas (c : Leg E X → Bool) {P : OSFourSpace → ℝ} {C : ℝ}
    (h : IRBound P C) (e : E) : Measurable (residual c P e) := by
  have hg (s : Bool) : Measurable (fun q : OSFourSpace => gain s ‖q‖) := by
    cases s
    · exact measurable_const
    · exact measurable_id.norm
  exact (Complex.continuous_ofReal.measurable.comp ((hg _).mul (hg _))).mul
    (Complex.continuous_ofReal.measurable.comp h.1)

def maxwell (q : OSFourSpace) := (‖q‖^2)⁻¹

omit [Fintype X] in
theorem cancel_all (q : E → OSFourSpace) :
    lines T L a b (residual (X:=X) (fun _ => true) maxwell) q =
      lines T L a b (fun _ _ => 1) q := by
  apply Finset.prod_congr rfl
  intro e _
  simp only [residual,ends,gain,if_true,maxwell,Complex.ofReal_mul,one_mul]
  rw [Complex.ofReal_inv,mul_assoc,←div_eq_inv_mul]
  simpa only [norm_neg] using closed_link T L (a e) (b e) (q e)

end UV.PairPlane.Diagonal
