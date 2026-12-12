import UV.CTRootedDepthContact

/-! Majorants independent of the interpolation parameter. The
majorant can depend on every accidental equality among transfers,
but only its integral enters the depth budget. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

abbrev CTLambda := Set.Icc (0:ℝ) 1
abbrev CTDepthField (Q E : Type*) := CTDepth → Q → CTLambda → GradedChargedLoop → E

def CTDepthEnvelope (f : CTDepthField Q ℝ) :=
  ∃ g : CTDepth → Q → GradedChargedLoop → ℝ,
    (∀ r s, Integrable (g r s) gradedChargedMeasure) ∧
    CTBudget (fun r s => ∫ x, g r s x ∂gradedChargedMeasure) ∧
    ∀ r s t x, f r s t x ≤ g r s x

namespace CTDepthEnvelope

variable {f g : CTDepthField Q ℝ}

omit [MeasurableSpace Q] in
theorem mono (hf : CTDepthEnvelope f) (h : ∀ r s t x, g r s t x ≤ f r s t x) :
    CTDepthEnvelope g := by
  obtain ⟨F,i,c,b⟩ := hf
  exact ⟨F,i,c,fun r s t x => (h r s t x).trans (b r s t x)⟩

omit [MeasurableSpace Q] in
theorem zero : CTDepthEnvelope (fun _ (_ : Q) _ _ => 0) := by
  refine ⟨fun _ _ _ => 0,fun _ _ => integrable_zero _ _ _,?_,fun _ _ _ _ => le_rfl⟩
  simp only [integral_zero]
  exact .const _

omit [MeasurableSpace Q] in
theorem add (hf : CTDepthEnvelope f) (hg : CTDepthEnvelope g) :
    CTDepthEnvelope (fun r s t x => f r s t x + g r s t x) := by
  obtain ⟨F,i,c,b⟩ := hf
  obtain ⟨G,j,d,e⟩ := hg
  refine ⟨fun r s x => F r s x + G r s x,fun r s => (i r s).add (j r s),?_,
    fun r s t x => add_le_add (b r s t x) (e r s t x)⟩
  exact (c.add d).mono (fun r s => le_of_eq (integral_add (i r s) (j r s)))

omit [MeasurableSpace Q] in
theorem scale (hf : CTDepthEnvelope f) {B : CTDepth → ℝ} (hc : CTCost B)
    (hB : ∀ r, 0 ≤ B r) (h : ∀ r s t x, 0 ≤ f r s t x) :
    CTDepthEnvelope (fun r s t x => B r * f r s t x) := by
  obtain ⟨F,i,c,b⟩ := hf
  refine ⟨fun r s x => B r * F r s x,fun r s => (i r s).const_mul _,?_,
    fun r s t x => mul_le_mul_of_nonneg_left (b r s t x) (hB r)⟩
  have hb : CTBudget (fun r (_ : Q) => B r) := ⟨B,hc,fun _ _ => le_rfl⟩
  simp only [integral_const_mul]
  exact hb.mul c (fun r s => integral_nonneg fun x =>
    (h r s ⟨0,le_rfl,zero_le_one⟩ x).trans (b r s _ x))

theorem marked (D : CTDepthModel ι) (w : RootWilsonRoute Q) (b c : Q → ℝ) :
    CTDepthEnvelope (fun r s _ x =>
      twoBandFrequencyBound D.m (x.1+b s)*twoBandFrequencyBound D.m (x.1+c s)*
        ‖w.value (D.M r).symbol s ((D.M r).momentum x.2)‖) := by
  let f := fun s (t : ℝ) => twoBandFrequencyBound D.m (t+b s)*twoBandFrequencyBound D.m (t+c s)
  let g := fun (r : CTDepth) (s : Q) k => ‖w.value (D.M r).symbol s ((D.M r).momentum k)‖
  have hf (s) : Integrable (f s) := (twoBand_frequency_product D.pos (b s) (c s)).1
  obtain ⟨C,hC,H⟩ := D.bounds w.order
  have h (r : CTDepth) (s : Q) : Summable (g r s) ∧ (∑' k, g r s k) ≤ C*r.val⁻¹^6 :=
    (H r w.direction (w.base s) (fun i => w.photon i s)).2
  have hg (r s) : Integrable (g r s) Measure.count := by
    rw [integrable_count_iff]
    simpa only [g,norm_norm] using (h r s).1
  refine ⟨fun r s x => f s x.1*g r s x.2,fun r s => (hf s).mul_prod (hg r s),?_,
    fun _ _ _ _ => le_rfl⟩
  have hπ := div_nonneg Real.pi_pos.le D.pos.le
  refine ⟨fun r => Real.pi/D.m*(C*r.val⁻¹^6),
    ⟨Real.pi/D.m*C,6,mul_nonneg hπ hC,fun r => le_of_eq (mul_assoc _ _ _).symm⟩,fun r s => ?_⟩
  dsimp only
  rw [gradedChargedMeasure,integral_prod_mul (f s) (g r s)]
  refine mul_le_mul (twoBand_frequency_product D.pos _ _).2 ?_ (integral_nonneg fun _ => norm_nonneg _) hπ
  rw [integral_countable' (hg r s)]
  simpa only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] using (h r s).2

end CTDepthEnvelope
end UV.SectorPlane
