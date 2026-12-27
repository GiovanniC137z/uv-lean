import UV.ZeroTwistTrace

/-! Restore the spin-summed trace in the unrestricted regularized
determinant limit. The physical cut retains all four components of
every carrier mode. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

def determinant (m : ℝ) :=
  limUnder atTop (fun s : Finset TorusMode => (1+spinCut (spin D hs a e ha m) s).det)

theorem complete_cuts {m T H : ℝ} (hy : Budget (divided D hs a e ha m) H)
    (ht : TraceBudget (spinTrace D hs a e ha m) T) :
    Tendsto (fun s : Finset TorusMode => (1+spinCut (spin D hs a e ha m) s).det)
      atTop (𝓝 (determinant D hs a e ha m)) ∧
    ‖determinant D hs a e ha m‖ ≤ Real.exp (T+H/2) := by
  let X := spin D hs a e ha m
  let f := fun p : RelativeSpinMode × RelativeSpinMode => ‖X p.1 p.2‖^2
  have hb : Summable f ∧ ∑' p, f p ≤ H := flatten_budget hy
  let τ := spinTrace D hs a e ha m
  obtain ⟨z,hz,hbound⟩ := unrestricted_det_limit X hb.1
  have tr (s : Finset TorusMode) : (spinCut X s).trace = ∑ k∈s,τ k := by
    rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
    exact Finset.sum_coe_sort s τ
  have trlim : Tendsto (fun s => (spinCut X s).trace) atTop (𝓝 (∑' k,τ k)) :=
    ht.1.hasSum.congr (fun s => (tr s).symm)
  have restored := (Complex.continuous_exp.continuousAt.tendsto.comp trlim).mul
    (spin_section_limit X hz)
  have h : Tendsto (fun s : Finset TorusMode => (1+spinCut X s).det)
      atTop (𝓝 (Complex.exp (∑' k,τ k)*z)) := by
    refine restored.congr (fun s => ?_)
    change Complex.exp (spinCut X s).trace * ((1+spinCut X s).det*
      Complex.exp (-(spinCut X s).trace))=_
    rw [mul_left_comm,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  have eq : determinant D hs a e ha m = Complex.exp (∑' k,τ k)*z := h.limUnder_eq
  rw [eq,norm_mul,Complex.norm_exp,Real.exp_add]
  refine ⟨h,mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ht.2))
    (hbound.trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _) (Real.exp_pos _).le⟩
  exact div_le_div_of_nonneg_right hb.2 (by norm_num)

theorem det_control {m : ℝ} (hm : 0 < m) (l : TorusMode) (hl : D.mom l = a+a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ (h : σ ∈ Set.Ioc (0:ℝ) 1) (e : ℝ)
      {A : V → V} (ha : ContDiff ℝ ∞ A), LatticePeriodic D.basis A →
      Tendsto (fun s : Finset TorusMode => (1+spinCut (spin D h a e ha.continuous m) s).det)
        atTop (𝓝 (determinant D h a e ha.continuous m)) ∧
      ‖determinant D h a e ha.continuous m‖ ≤ Real.exp (C/σ^4) := by
  obtain ⟨T,hT,ht⟩ := trace_bound D a hm l hl
  obtain ⟨H,hH,hy⟩ := shifted_budget D a hm
  refine ⟨T+H/2,by positivity,?_⟩
  intro σ hs e A ha hp
  rw [show (T+H/2)/σ^4=T/σ^4+H/σ^4/2 by ring]
  exact complete_cuts D hs a e ha.continuous (hy σ hs e ha.continuous) (ht σ hs e ha hp)

end UV.RelativeSpectrum.Twist