import UV.AxialBridgeDensity

/-! Propagate a return weight along either arm of any dyadic observation grid. The distinguished mark stays at the common vertex. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialBridge

open UV.OpticalPairVolume UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalMoment.RadialCut
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.OpticalMoment (law)
open ProbabilityTheory
local notation "μ" => radialMeasure
local notation "J" => Ioo (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
attribute [local instance] lawProb
variable {r s h b t u T : ℝ}


theorem symmetric (t r s : ℝ) : D t r s=D t s r := by
  by_cases hr : r∈J
  · by_cases hs : s∈J
    · exact D_symm t hr hs
    rw [outside t (Or.inr hs),outside t (Or.inl hs)]
  rw [outside t (Or.inl hr),outside t (Or.inr hr)]

theorem advance (hh : 0<h) (ht : 0<t) (r s : ℝ) :
    (∫⁻ x,D t x s ∂neutralGroundKernel h r)=D (h+t) r s := by
  by_cases hr : r∈J
  · by_cases hs : s∈J
    · exact cycle_step hh ht hr hs
    simp only [outside _ (Or.inr hs),lintegral_zero]
  rw [neutralGroundKernel,Kernel.piecewise_apply,if_neg hr,Kernel.lintegral_id,
    outside _ (Or.inl hr),outside _ (Or.inl hr)]

theorem advance_grid (hh : 0<h) (ht : 0<t) (n : ℕ) (r s : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ p,D t (p 0) s*f (p n) ∂run h n r)=D (n*h+t) r s*f r := by
  induction n generalizing t with
  | zero =>
    rw [run,Kernel.lintegral_deterministic,Nat.cast_zero,zero_mul,zero_add]
    rfl
  | succ n ih =>
    have mt : Measurable (fun x => D t x s) := (D_m t).comp (measurable_id.prodMk measurable_const)
    have hm (k : ℕ) : Measurable (fun p : NeutralGrid => D t (p 0) s*f (p k)) :=
      (mt.comp (measurable_pi_apply (0:ℕ))).mul
        (hf.comp (measurable_pi_apply k))
    rw [run_succ hh n r (hm (n+1))]
    have he (p : NeutralGrid) :
        (∫⁻ x,D t (UV.OpticalMoment.RadialCut.insert p x 0) s*f (UV.OpticalMoment.RadialCut.insert p x (n+1)) ∂neutralGroundKernel h (p 0))=
        D (h+t) (p 0) s*f (p n) := by
      simp only [insert_zero,insert_next]
      rw [lintegral_mul_const _ mt,advance hh ht]
    simp_rw [he]
    rw [ih (add_pos hh ht),show (↑(n+1):ℝ)*h+t=n*h+(h+t) by push_cast;ring]

theorem read_grid (hh : 0<h) (ht : 0<t) (n : ℕ) (r s : ℝ) :
    (∫⁻ p,D t s (p 0) ∂run h n r)=D (n*h+t) r s := by
  have e := advance_grid hh ht n r s (fun _ => 1) measurable_const
  simp only [mul_one] at e
  rw [←e]
  exact lintegral_congr fun _ => symmetric ..

end UV.AxialBridge
