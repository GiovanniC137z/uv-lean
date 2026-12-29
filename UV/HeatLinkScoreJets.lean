import UV.HeatLinkVariationExpected

/-! Cauchy bounds for every fixed derivative of the ordinary determinant, uniform in the background at fixed volume. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.BoundedHop UV.HeatBulk.Variation
variable {a m R : ℝ} {b : Frame} (F B : Connection b) (e : ℝ) (ha : 0 < a)

open UV.WilsonCharge UV.CellSpectrum

def weight (m t : ℝ) := weightAt ha e m (shift F B t)

def cap (b : Frame) (ha : 0 < a) (m e M : ℝ) (n : ℕ) :=
  ‖e‖^n * (responseConstant (tableCost b ha m 0) n *
    markScale (fun k => tableCost b ha m k * M^k) n ^ n)

theorem real_jet {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun x => (f x:ℂ)) = fun x => Complex.ofReal (iteratedDeriv n f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    have l := h.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _))
    exact funext fun t => (l t).hasDerivAt.ofReal_comp.deriv

theorem entry_cap {I : Type} [Countable I] (d : HilbertBasis I ℂ (SpinSpace b))
    (q : ℝ) (k : ℕ) :
    ‖entries F B e ha d m k q‖ ≤ tableCost b ha m k * B.M ^ k := by
  rw [entries,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul]
  exact (mul_le_mul_of_nonneg_left (table_bound (spinVolume b) d (spinJet F B e ha k q))
    (norm_nonneg _)).trans_eq (by simp only [spinJet,tableCost];ring)

theorem jet_bound (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n (weight F B e ha m) t‖ ≤ cap b ha m e B.M n := by
  let d := blockBasis (position b)
  let A := entries F B e ha d m
  let g := restoredHS ∘ A 0
  obtain ⟨ht,r⟩ := iterated_family A (mark_derivative F B e ha d m)
  have h : ContDiff ℝ ∞ g := (smooth_restored_weight ht).1
  have y : (fun z => (weight F B e ha m z:ℂ)) = fun z => g (e*z) := by
    ext z : 1
    rw [weight,exact_weight,show g (e*z) = restoredHS (A 0 (e*z)) from rfl,
      show A 0 (e*z) = _ from original F B e ha d m z]
  have j : ∀ k,‖iteratedDeriv k (A 0) (e*t)‖ ≤ tableCost b ha m k * B.M ^ k := by
    intro k
    rw [r]
    exact entry_cap F B e ha d _ _
  have l : ‖iteratedDeriv n g (e*t)‖ ≤ responseConstant (tableCost b ha m 0) n *
      markScale (fun k => tableCost b ha m k * B.M^k) n ^ n := by
    simpa only [pow_zero,mul_one] using (real_charge_cauchy_bound ht (e*t) n j).2
  rw [←Complex.norm_real,←show iteratedDeriv n (fun z => (weight F B e ha m z:ℂ)) t =
    Complex.ofReal (iteratedDeriv n (weight F B e ha m) t) from congrFun (real_jet
      (show ContDiff ℝ ∞ (weight F B e ha m) from smooth_weight F B e ha) n) t,
    y,iteratedDeriv_comp_const_smul (h.of_le (WithTop.coe_le_coe.mpr le_top)) e,norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left l (by positivity)

theorem uniform_jet {M : ℝ} (hm : 0 ≤ M) (h : ∀ x, ‖B.A x‖ ≤ M) (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n (weight F B e ha m) t‖ ≤ cap b ha m e M n := by
  let C : Connection b := { B with M := M, hm := hm, hb := h }
  exact jet_bound F C e ha n t


end UV.HeatBulk.Score
