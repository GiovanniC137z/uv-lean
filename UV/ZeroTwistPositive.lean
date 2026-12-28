import UV.ZeroTwistDet
import UV.ZeroShiftChiral

/-! Positive real determinant at each field. The lower bound is
uniform in the finite Fourier section at fixed width. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

open Chiral Real

theorem twist_positive {m : ℝ} (hm : 0 < m) (l : TorusMode) (hl : D.mom l = a+a)
    (hA : ContDiff ℝ ∞ A) (hp : LatticePeriodic D.basis A) :
    0 < (determinant D hs a e hA.continuous m).re ∧
      (determinant D hs a e hA.continuous m).im = 0 := by
  obtain ⟨B,_,bound⟩ := raw_budget D
  let U := B/σ^6
  let Y := flatten (block D hs a e hA.continuous)
  let f := fun p : RelativeSpinMode × RelativeSpinMode => ‖Y p.1 p.2‖^2
  have sf : Summable f ∧ ∑' p, f p ≤ U := flatten_budget (bound σ hs a e hA.continuous)
  have budget (s : Finset TorusMode) : squareSum (perturbation D hs a e hA.continuous s) ≤ U :=
    (spin_double_sum f s).trans_le ((sf.1.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans sf.2)
  let X := spin D hs a e hA.continuous m
  let τ := spinTrace D hs a e hA.continuous m
  let z := determinant D hs a e hA.continuous m
  obtain ⟨_,_,hb⟩ := trace_bound D a hm l hl
  obtain ⟨_,_,hd⟩ := det_control D a hm l hl
  have tr : Summable τ := (hb σ hs e hA hp).1
  have lim : Tendsto (fun s : Finset TorusMode => (1+spinCut X s).det) atTop (𝓝 z) :=
    (hd σ hs e hA hp).1
  have h (s : Finset TorusMode) := lower hm (shifted_kinetic D a s).1
    (shifted_perturbation D hs a e hA.continuous s hp).1 (kinetic_chiral D s).2.1
    (shifted_kinetic D a s).2 (shifted_perturbation D hs a e hA.continuous s hp).2
    (shifted_factor D hs a e hA.continuous s hm) (budget s)
  have re : 0 ≤ z.re := ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp lim) (fun s => (h s).1.le)
  have im : z.im=0 := tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp lim) (tendsto_const_nhds.congr (fun s => (h s).2.1.symm))
  have trlim : Tendsto (fun s => (spinCut X s).trace) atTop (𝓝 (∑' k,τ k)) := by
    refine tr.hasSum.congr (fun s => Eq.symm ?_)
    rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
    exact Finset.sum_coe_sort s τ
  have nn : 0 < ‖z * Complex.exp (-(∑' k,τ k))‖ :=
    lt_of_lt_of_le (exp_pos _) (ge_of_tendsto' (lim.mul (Complex.continuous_exp.continuousAt.tendsto.comp
      trlim.neg)).norm (fun s => (h s).2.2))
  refine ⟨re.lt_of_ne (fun eq => ?_),im⟩
  rw [show z=0 from Complex.ext eq.symm im,zero_mul,norm_zero] at nn
  exact lt_irrefl _ nn

end UV.RelativeSpectrum.Twist