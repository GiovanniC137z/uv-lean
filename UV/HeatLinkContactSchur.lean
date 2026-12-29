import UV.HeatLinkContactKernel
import UV.ContinueTwoBandFourierSchurTest

/-! An L¹ estimate for the Gaussian envelope, including the spin counting measure, gives a volume-independent operator bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {σ : ℝ} (hs : 0<σ) (e : ℝ)
variable (S : List (Connection b)) (F B : Connection b)

open UV.CriticalWilson
open private spin_integral from UV.CriticalWilsonSpin

theorem even (b : Frame) (z : V) : coat b σ (-z) = coat b σ z := by
  rw [coat,coat,←(Equiv.neg (Net b)).tsum_eq (fun k => ENNReal.ofReal
    (shell σ ((k:V)+ -z)))]
  apply tsum_congr
  intro k
  change ENNReal.ofReal (shell σ (-(k:V)+ -z)) = _
  simp only [shell,density_eq,←neg_add,norm_neg]

include hs in
theorem uniform {g : SpinPoint → ℂ} (hg : Measurable g) (x : V) {P : ℝ} (hp : 0 ≤ P)
    (h : ∀ y, ‖g y‖ₑ ≤ ENNReal.ofReal P * coat b σ (y.1-x)) :
    (∫ y, ‖g y‖ ∂spinVolume b) ≤ 4*P*σ⁻¹ := by
  have j : (∫⁻ y, coat b σ (y-x) ∂cellVolume b) = ENNReal.ofReal σ⁻¹ := by
    apply (unfold_lifts b (fun z => ENNReal.ofReal (shell σ z)) _ x).trans (shell_unit hs)
    simp only [shell,density_eq]; fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => norm_nonneg (g y))
    hg.norm.aestronglyMeasurable]
  simp_rw [ofReal_norm_eq_enorm]
  rw [spin_integral b hg.enorm]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply (lintegral_mono fun y => Finset.sum_le_sum (s:=Finset.univ) fun i _ => h (y,i)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ←mul_assoc]
  rw [lintegral_const_mul' _ _ (by finiteness),j,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_ofNat]

include hs in
theorem schur {G : SlabKernel.Bounded SpinPoint} {P : ℝ} (hp : 0 ≤ P)
    (h : ∀ x y,‖G.val x y‖ₑ ≤ ENNReal.ofReal P * coat b σ (y.1-x.1)) :
    ‖SlabKernel.operator (spinVolume b) G‖ ≤ 4*P*σ⁻¹ := by
  apply SlabKernel.schur_test _ _ (by positivity)
  · exact fun x => uniform hs (G.measurable.comp (measurable_const.prodMk measurable_id))
      x.1 hp (h x)
  intro y
  apply uniform hs (g:=fun x => G.val x y)
    (G.measurable.comp (measurable_id.prodMk measurable_const)) y.1 hp
  intro x
  rw [←even b (x.1-y.1),neg_sub]
  exact h _ _


end UV.SlabPhoton.Contact
