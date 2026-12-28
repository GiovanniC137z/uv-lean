import UV.ZeroDressedTable

/-! Identification of a shifted vacuum. The amplitudes w and t
are independent. The real Maxwell shift will ultimately have
t proportional to the electric charge. -/

noncomputable section
open MeasureTheory Filter Real UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open UV.RelativeSoft UV.BoundedHop UV.WilsonCharge UV.CellSpectrum
open scoped RealInnerProductSpace ContDiff Topology
namespace UV.PhysicalShift

set_option maxHeartbeats 1400000

local notation "V" => OSFourSpace
variable (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0 < σ) (F G : UV.BoundedHop.Field) (w : ℝ)

variable (t : ℝ) (H : UV.BoundedHop.Field) (v : ℝ)
  (hh : ∀ x, v • H.A x = w • G.A x + t • F.A x)

include hh in
theorem line_sum (x z : V) :
    v * line H.A x z = w * line G.A x z + t * line F.A x z := by
  have hi (E : UV.BoundedHop.Field) (a : ℝ) :
      IntervalIntegrable (fun s : ℝ => a * ⟪z,E.A (x+s • z)⟫) volume 0 1 := by
    have h := E.ha
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  unfold line
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add (hi G w) (hi F t)]
  exact intervalIntegral.integral_congr fun s _ => by
    simp only [←real_inner_smul_right,hh,inner_add_right]

include hh in
theorem dressed_zero (x y : V) (i j : Fin 4) :
    fieldEntry b F G w 0 σ t x y i j = entry b H 0 σ v x y i j := by
  apply tsum_congr
  intro l
  have he := line_sum F G w t H v hh x (l.val+(y-x))
  unfold line at he
  simp only [dressed,marked,pow_zero,one_mul,liftedEntry,chordPhase]
  rw [he,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

variable {I : Type} [Countable I] [DecidableEq I]
  (d : HilbertBasis I ℂ (SpinSpace b)) (m : ℝ)

omit [Countable I] [DecidableEq I] in
include hh in
theorem dressed_table_value :
    dressedTable b hs F G w d m 0 t = jetTable b hs H d m 0 v := by
  let X := fieldKernel b hs F G w 0 t
  let Y := UV.BoundedHop.kernel b hs H 0 v
  have op : SlabKernel.operator (spinVolume b) X = SlabKernel.operator (spinVolume b) Y := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [SlabKernel.operator_coe (spinVolume b) X f,
      SlabKernel.operator_coe (spinVolume b) Y f] with x hx hy
    rw [hx,hy]
    exact integral_congr_ae (ae_of_all _ fun y => congrArg (· * f y)
      (dressed_zero b F G w t H v hh x.1 y.1 x.2 y.2))
  have he : table (spinVolume b) d X = table (spinVolume b) d Y := by
    ext p : 2
    change inner ℂ (d p.1) (SlabKernel.operator (spinVolume b) X (d p.2)) =
      inner ℂ (d p.1) (SlabKernel.operator (spinVolume b) Y (d p.2))
    rw [op]
  exact congrArg (fun R => ((0:ℂ),(m:ℂ)⁻¹ • R)) he

variable (D : ChordFrame)

include hh in
theorem translated_vacuum (hA : ContDiff ℝ ∞ H.A) (hp : LatticePeriodic D.basis H.A) :
    shiftedValue D.basis hs F G w (blockBasis D) m t =
      (scalarDet D hs H m v : ℂ) := by
  rw [shiftedValue,Function.comp_apply,dressed_table_value D.basis hs F G w t H v hh,
    scalarDet_eq D hs H m hA hp]

omit [Countable I] in
theorem probe_swap :
    shiftedValue b hs F G w d m t = shiftedValue b hs G F t d m w := by
  have he (x z : V) (i j : Fin 4) :
      dressed F G w 0 σ t x z i j = dressed G F t 0 σ w x z i j := by
    simp only [dressed,marked,pow_zero,one_mul,liftedEntry]
    exact mul_left_comm _ _ _
  have eq : fieldKernel b hs F G w 0 t = fieldKernel b hs G F t 0 w := by
    unfold fieldKernel
    simp only [fieldEntry,he,pow_zero]
  simp only [shiftedValue,Function.comp_apply,dressedTable,eq]

end UV.PhysicalShift