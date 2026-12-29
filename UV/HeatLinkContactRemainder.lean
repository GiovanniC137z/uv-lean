import UV.HeatLinkContactList

/-! The quadratic error in a new real direction costs exactly the two corresponding extra marks, even with arbitrary previous marks and a background. -/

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
open UV.RelativeSoft.Chord

open private generator from UV.WilsonChargePhase

theorem shifted (x z : V) (i j : Fin 4) (t : ℝ) :
    lift σ e S (shift F B t) x z i j =
      phaseMark 0 t (-angleAt e B x z) * lift σ e S F x z i j := by
  have p : line (shift F B t).A x z = line F.A x z + t * line B.A x z := by
    rw [line_plus (F:=F) (B:=dilation B t) (fun _ => rfl)]
    simp only [dilation,line,real_inner_smul_right,intervalIntegral.integral_const_mul]
  have u : chordPhase e (shift F B t).A x z =
      phaseMark 0 t (-angleAt e B x z) * chordPhase e F.A x z := by
    change unit (e*line (shift F B t).A x z) =
      phaseMark 0 t (-angleAt e B x z) * unit (e*line F.A x z)
    rw [p,show e*(line F.A x z+t*line B.A x z) =
      t*angleAt e B x z + e*line F.A x z by unfold angleAt;ring,unit_add]
    simp only [phaseMark,generator,unit,pow_zero,one_mul,Complex.ofReal_mul,
      Complex.ofReal_neg,neg_mul_neg,mul_comm,mul_left_comm]
  simp only [lift,liftedEntry,u]
  ring

theorem quadratic (x z : V) (i j : Fin 4) (t h : ℝ) :
    ‖lift σ e S (shift F B (t+h)) x z i j - lift σ e S (shift F B t) x z i j -
      h • lift σ e (B::S) (shift F B t) x z i j‖ ≤
    (3*‖h‖^2)*‖lift σ e (B::B::S) F x z i j‖ := by
  have q : dot e B x z * phaseMark 0 t (-angleAt e B x z) =
      phaseMark 1 t (-angleAt e B x z) := by
    simp [dot,phaseMark,generator,mul_comm]
  rw [prepend,shifted,shifted,←mul_assoc,q,←smul_mul_assoc,←sub_mul,←sub_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_right (marked_charge_remainder 0 t h (-angleAt e B x z))
    (norm_nonneg _)).trans_eq
  rw [prepend,prepend e S,norm_mul,norm_mul (dot e B x z),dot_size,abs_neg,Real.norm_eq_abs]
  ring


end UV.SlabPhoton.Contact
