import UV.PauliFierzEnergy

/-! The exponential envelope over all sectors up to a word's degree. The estimate is a finite polynomial in inverse depth after the weight is integrated. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def roof (N:ℕ) (a:ℝ) (x:Config) := if x.length≤N then tailWeight a x else 0
def budget (N:ℕ) (a:ℝ) :=
  ∑ n∈Finset.range (N+1),(wt n).toReal*(2*δ*(π/(a/2)^2))^n

theorem roof_m (N:ℕ) (a:ℝ) : Measurable (roof N a) :=
  Measurable.ite (measurableSet_le length_m measurable_const) (tailWeight_m a) measurable_const
theorem roof_nn (N:ℕ) (a:ℝ) (x:Config) : 0≤roof N a x := by
  unfold roof tailWeight
  split <;> positivity

theorem roof_out {N n:ℕ} (e:n∉Finset.range (N+1)) (a:ℝ) :
    roof N a=ᵐ[sheet n] 0 := by
  have h:¬n≤N:=fun l=>e (Finset.mem_range.mpr (Nat.lt_succ_of_le l))
  filter_upwards [on_sheet n] with x r
  rw [roof,r,if_neg h];rfl

theorem roof_int (N:ℕ) {a:ℝ} (h:0<a) :
    Integrable (roof N a) fock ∧ (∫ x,roof N a x ∂fock)=budget N a := by
  have i:Integrable (roof N a) fock:=by
    refine ⟨(roof_m N a).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm,fock_lintegral,tsum_eq_sum (s:=Finset.range (N+1))]
    · apply ENNReal.sum_lt_top.mpr
      intro n _
      refine ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (wt_ne n)) ?_
      refine lt_of_le_of_lt (lintegral_mono (g:=fun x=>‖tailWeight a x‖ₑ) ?_)
        (tailWeight_int h n).1.hasFiniteIntegral
      intro x
      dsimp only [roof]
      split <;> simp
    intro n e
    rw [lintegral_congr_ae (show (fun x=>‖roof N a x‖ₑ)=ᵐ[sheet n] 0 from
      (roof_out e a).mono fun x h=>by simp [h])]
    simp
  refine ⟨i,?_⟩
  rw [integral_sum_measure i,tsum_eq_sum (s:=Finset.range (N+1))]
  · apply Finset.sum_congr rfl
    intro n e
    have j:roof N a=ᵐ[sheet n] tailWeight a:=by
      filter_upwards [on_sheet n] with x r
      rw [roof,r,if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp e))]
    rw [integral_smul_measure,smul_eq_mul,integral_congr_ae j,(tailWeight_int h n).2]
  intro n e
  rw [integral_smul_measure,integral_congr_ae (roof_out e a)]
  simp

end UV.PauliFierz
