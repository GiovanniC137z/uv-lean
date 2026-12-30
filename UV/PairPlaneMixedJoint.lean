import UV.PairPlaneMixedVolume

/-! The partial derivatives in the interval momenta depend jointly continuously on all times and momenta. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 450000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem derivatives_smooth {f : X → E → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (d : ℕ) :
    ContDiff ℝ ∞ (fun z : X × E => iteratedFDeriv ℝ d (f z.1) z.2) := by
  induction d with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.contDiff.comp hf
  | succ d ih =>
    let g := fun (z : X × E) => iteratedFDeriv ℝ d (f z.1)
    have hs : ContDiff ℝ ∞ (Function.uncurry g) :=
      ih.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (d+1) => E) ℝ).symm.contDiff.comp
      (hs.fderiv contDiff_snd ENat.coe_top_add_one.le)

theorem row_joint (e : Fin j → ℕ) (a : Pol j) :
    ContDiff ℝ ∞ (Function.uncurry fun z : ℝ × Times j => row e a z.1 z.2) := by
  let G := fun (i : Fin (j+1)) (z : (ℝ × Times j) × Row j) => gaps z.1.1 z.1.2 i
  have hG (i) : ContDiff ℝ ∞ (G i) := by
    induction i using Fin.lastCases with
    | last => simp only [G,gaps,Fin.snoc_last]; fun_prop
    | cast k => simp only [G,gaps,Fin.snoc_castSucc]; fun_prop
  change ContDiff ℝ ∞ (fun z : (ℝ × Times j) × Row j =>
    ∏ i, atom (degree e i) (a i) (G i z) (z.2 i))
  apply contDiff_prod
  intro i _
  have hp : ContDiff ℝ ∞ (fun z : (ℝ × Times j) × Row j => z.2 i) := by fun_prop
  exact (((innerSL ℝ (a i).val).contDiff.comp hp).pow _).mul
    (Real.contDiff_exp.comp (((hG i).mul ((contDiff_norm_sq ℝ).comp hp)).neg))

theorem marked_continuous {f : X → E → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (w : Fin d → E) :
    Continuous (fun z : X × E => iteratedFDeriv ℝ d (f z.1) z.2 w) := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => E) ℝ w).continuous.comp
    (derivatives_smooth hf d).continuous

theorem marked_joint (e : Fin j → ℕ) (a : Pol j) (w : Fin d → Row j) :
    Continuous (fun z : (ℝ × Times j) × (Momentum × Row j) =>
      markedRow e a z.2.2 w z.1.1 z.1.2 z.2.1) := by
  have hc := marked_continuous (row_joint e a) w
  have hu : Continuous (fun z : (ℝ × Times j) × (Momentum × Row j) =>
      (z.1, fun i => z.2.1 + z.2.2 i)) := by fun_prop
  have hv := hc.comp hu
  simp only [Function.comp_def] at hv
  unfold markedRow
  exact hv

end UV.PairPlane.Rooted
