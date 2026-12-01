import UV.SwitchedProbeMarks
import UV.WilsonChargeElectricPartition

/-! Mixed derivatives in the spatial background of the two-link Wilson phase. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory UV.SectorPlane
open scoped RealInnerProductSpace
open private probePoint_continuous from UV.SwitchedProbeReadout
open private exp_zero_jet from UV.WilsonChargeElectricPartition
attribute [local instance] Real.fact_zero_lt_one

private theorem probe_integrable {T : ℝ} (L : ℝ) (B : SlabProbe T)
    (s : Icc (0:ℝ) T) (r : ℝ) (x : Spatial) :
    Integrable (fun q => B (s,probePoint L (x+readoutOffset r q))) readoutLaw := by
  have h := probePoint_continuous L
  apply (integrable_const ‖B‖).mono' (by unfold readoutOffset; fun_prop)
  exact ae_of_all _ fun q => B.norm_coe_le_norm _

private theorem chord_integrable {T : ℝ} (L : ℝ) (B : SlabProbe T)
    (s : Icc (0:ℝ) T) (r : ℝ) (x z : Spatial) :
    IntervalIntegrable (fun h : ℝ => ⟪harmonicProbe L B s r (x+h • z),z⟫) volume 0 1 :=
  (((harmonic_probe_continuous L B).comp (show Continuous (fun h : ℝ => (s,r,x+h • z)) by fun_prop)).inner
    continuous_const).intervalIntegrable 0 1

def probeChordFunctional {T : ℝ} (L : ℝ) (s : Icc (0:ℝ) T) (r : ℝ) (x z : Spatial) :
    SlabProbe T →L[ℝ] ℝ := by
  let F : SlabProbe T →ₗ[ℝ] ℝ := {
    toFun := fun B => probeChord L B s r x z
    map_add' := by
      intro A B
      have add (y : Spatial) : harmonicProbe L (A+B) s r y =
          harmonicProbe L A s r y + harmonicProbe L B s r y :=
        integral_add (probe_integrable L A s r y) (probe_integrable L B s r y)
      simp only [probeChord,add,inner_add_left]
      exact intervalIntegral.integral_add (chord_integrable L A s r x z) (chord_integrable L B s r x z)
    map_smul' := by
      intro c A
      have sm (y : Spatial) : harmonicProbe L (c • A) s r y = c • harmonicProbe L A s r y :=
        integral_smul c _
      simp only [probeChord,sm,real_inner_smul_left,intervalIntegral.integral_const_mul]
      rfl }
  exact F.mkContinuous ‖z‖ (fun A => (probe_chord_bound L A s r x z).trans_eq (mul_comm ..))

/-- With a signed electric coupling e, both oriented chords are evaluated
on the same background. The sign convention can be reversed by e ↦ −e. -/
def probeWilsonPhase {T : ℝ} (e L : ℝ) (s t : Icc (0:ℝ) T) (r u : ℝ)
    (x z w : Spatial) (B : SlabProbe T) :=
  Complex.exp ((Complex.I*(e:ℂ))*((probeChord L B s r x z + probeChord L B t u (x+z) w:ℝ):ℂ))

/-- The actual Fréchet derivative at zero background in arbitrary probe
directions gives the complete signed mark, including repeated hits. -/
theorem probe_wilson_derivative {T : ℝ} (e L : ℝ) (s t : Icc (0:ℝ) T) (r u : ℝ)
    (x z w : Spatial) {m : ℕ} (B : Fin m → SlabProbe T) :
    iteratedFDeriv ℝ m (probeWilsonPhase e L s t r u x z w) 0 B =
      (Complex.I*(e:ℂ))^m*(probeMarks L B s t r u x z w:ℂ) := by
  let P := probeChordFunctional L s r x z + probeChordFunctional L t u (x+z) w
  let Q : SlabProbe T →L[ℝ] ℂ := (Complex.I*(e:ℂ)) • (Complex.ofRealCLM.comp P)
  have rep : probeWilsonPhase e L s t r u x z w = Complex.exp ∘ Q := rfl
  rw [rep,Q.iteratedFDeriv_comp_right (Complex.contDiff_exp (𝕜:=ℝ) (n:=m)) 0 le_rfl]
  change iteratedFDeriv ℝ m Complex.exp (Q 0) (fun i => Q (B i))=_
  rw [map_zero,exp_zero_jet]
  change ∏ i,((Complex.I*(e:ℂ))*((_ + _:ℝ):ℂ))=_
  rw [Finset.prod_mul_distrib]
  simp [probeMarks]
  exact Or.inl rfl

end UV.ClosedReturn
