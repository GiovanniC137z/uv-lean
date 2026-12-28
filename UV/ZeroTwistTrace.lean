import UV.ZeroTwinGrid
import UV.ZeroTwistPair

/-! The antiperiodic ordinary trace, summed by complete spin
blocks. The interpolation coefficients and the shift of the
Fourier indices are exact. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

theorem trace_average {f g : TorusMode → ℂ} {C : ℝ}
    (hf : TraceBudget f C) (hg : TraceBudget g C) :
    TraceBudget (fun k => (2:ℂ)⁻¹ * (f k + g k)) C := by
  have hh := trace_add hf hg
  refine ⟨hh.1.mul_left _,?_⟩
  rw [tsum_mul_left,norm_mul,norm_inv]
  have h : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h]
  exact (mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq (by ring)

def spinTrace (m : ℝ) (k : TorusMode) :=
  ∑ i : Fin 4, spin D hs a e ha m (i,k) (i,k)

theorem trace_identity {m : ℝ} (hm : 0 < m) :
    spinTrace D hs a e ha m = fun k => (2:ℂ)⁻¹ *
      (comparison D hs a e ha m k + neighbor D hs a e ha m k) -
      errorTerm D hs a e ha m k := by
  funext k
  change (divided D hs a e ha m k k).trace = _
  rw [divided,half_step hm,mul_sub,Matrix.mul_smul,mul_add,Matrix.trace_sub,
    Matrix.trace_smul,Matrix.trace_add]
  rfl

theorem trace_bound {m : ℝ} (hm : 0 < m) (l : TorusMode) (hl : D.mom l = a+a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ (h : σ ∈ Set.Ioc (0:ℝ) 1) (e : ℝ)
      {A : V → V} (ha : ContDiff ℝ ∞ A), LatticePeriodic D.basis A →
      TraceBudget (spinTrace D h a e ha.continuous m) (C/σ^4) := by
  obtain ⟨T,hT,ht⟩ := comparison_bound D hm
  obtain ⟨B,hB,hb⟩ := raw_budget D
  have hn : 0 ≤ totalTail D a m := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨T+(B+16*totalTail D a m),by positivity,?_⟩
  intro σ h e A hA hp
  have hp₀ := ht σ h a e hA hp
  have hp₂ := neighbor_bound D h a e hA.continuous l hl (ht σ h _ e hA hp)
  have hr := residual_budget D h a e hA.continuous hm (hb σ h a e hA.continuous)
  rw [trace_identity D h a e hA.continuous hm,add_div]
  exact trace_sub (trace_average hp₀ hp₂) hr

end UV.RelativeSpectrum.Twist