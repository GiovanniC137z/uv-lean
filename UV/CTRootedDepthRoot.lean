import UV.CTRootedDepthChain

/-! The marked root carries a common power cost for both estimates
used by the chain induction. Its trace retains the Hamiltonian in
the numerator only after the odd signed contact has cancelled. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

namespace CTDepthModel

variable (D : CTDepthModel ι)

def green (d : Q → RootMomentum) : CTDepthField Q Mat :=
  fun r s t x => (D.M r).rooted.inverse (D.M r).mass t.val ((D.M r).chargedPoint x+d s)

omit [MeasurableSpace Q] in
theorem green_bound (d : Q → RootMomentum) (r s t x) :
    ‖D.green d r s t x‖ ≤ twoBandFrequencyBound D.m (x.1+(d s).1) := by
  rw [green,D.mass]
  exact GradedHopping.resolvent_bound _ D.pos _

theorem hamiltonian_budget [Nonempty ι] :
    CTBudget (fun r (p : CTLambda × Spatial) =>
      ‖(((D.M r).carrier p.2).scale p.1.val).hamiltonian D.m‖) := by
  obtain ⟨C,h,b⟩ := D.bounds 0
  have hf : CTBudget (fun r (p : CTLambda × Spatial) => ‖(D.M r).symbol p.2‖) := by
    refine ⟨fun r => C*r.val⁻¹^6,⟨C,6,h,fun _ => le_rfl⟩,fun r p => ?_⟩
    simpa [gradedWilsonMark,iteratedFDeriv_zero_apply] using
      (b r Fin.elim0 0 Fin.elim0).1 p.2
  apply ((CTBudget.const |D.m|).add hf).mono
  intro r p
  apply (GradedHopping.hamiltonian_bound _ _).trans
  apply add_le_add le_rfl
  simp only [GradedHopping.scale,(D.M r).hopping,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg p.1.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) p.1.property.2

theorem marked_root [Nonempty ι] (d : Q → RootMomentum) (w : RootWilsonRoute Q) :
    CTDepthChain D (fun r s t x => D.green d r s t x * D.root w s ((D.M r).chargedPoint x) r) := by
  let b := fun s => (d s).1
  constructor
  · obtain ⟨B,hB,h0,h⟩ := D.hamiltonian_budget.cap
    have hc := (CTCost.const (Fintype.card ι:ℝ)).mul hB (fun _ => Nat.cast_nonneg _) h0
    apply ((CTDepthEnvelope.marked D w b b).scale hc (fun r => mul_nonneg (Nat.cast_nonneg _) (h0 r))
      (fun _ _ _ _ => mul_nonneg (mul_nonneg (ct_freq_nonneg _ _) (ct_freq_nonneg _ _)) (norm_nonneg _))).mono
    intro r s t x
    let k := ((D.M r).chargedPoint x + d s).2
    let A := ((D.M r).carrier k).scale t.val
    let V := D.root w s ((D.M r).chargedPoint x) r
    have hslot (k : Spatial) : (D.M r).grading*(D.M r).symbol k = -((D.M r).symbol k*(D.M r).grading) := by
      simpa only [(D.M r).fixed,(D.M r).hopping] using ((D.M r).carrier k).odd
    have hV : A.beta*V = -(V*A.beta) := by
      simpa only [A,V,GradedHopping.scale,(D.M r).fixed,root,ctRoot,RootWilsonRoute.value,
        GradedMatterModel.rooted,GradedMatterModel.chargedPoint] using
        graded_wilson_odd _ _ hslot w.direction (w.base s) (fun i => w.photon i s) ((D.M r).momentum x.2)
    rw [green,D.mass]
    apply (A.contact_bound D.pos (x.1+b s) V hV).trans
    have hh : ‖A.hamiltonian D.m‖ ≤ B r := h r (t,k)
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (Nat.cast_nonneg _)) (norm_nonneg V)) (sq_nonneg _)).trans_eq
    change _ = (Fintype.card ι:ℝ)*B r*(twoBandFrequencyBound D.m (x.1+b s)*
      twoBandFrequencyBound D.m (x.1+b s)*‖V‖)
    ring
  · intro c
    apply (CTDepthEnvelope.marked D w c b).mono
    intro r s t x
    dsimp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (D.green_bound d r s t x) (norm_nonneg _))) (ct_freq_nonneg _ _)

theorem root_chain [Nonempty ι] (d : Q → RootMomentum) {f} (hf : CTCombination D.root f) :
    CTDepthChain D (fun r s t x => D.green d r s t x * f s ((D.M r).chargedPoint x) r) := by
  induction hf with
  | zero => simp only [Pi.zero_apply,mul_zero]; exact .zero
  | atom w => exact D.marked_root d w
  | add _ _ ha hb => simp only [Pi.add_apply,mul_add]; exact ha.add hb
  | scale u _ M h _ ih => simp only [Pi.smul_apply,mul_smul_comm]; exact ih.scale u h

end CTDepthModel
end UV.SectorPlane
