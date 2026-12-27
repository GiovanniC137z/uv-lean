import UV.ZeroWindowDet
import UV.ZeroSectionMean

/-! Remove the real transverse-mode window inside each charged
section. The calculation keeps the external photon observable fixed. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft
open UV.WilsonCharge UV.BoundedHop UV.ChargeGrowth UV.FurtherCurvatureShell
open UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential UV.NextCurvatureLaw
open UV.ContinueCurvatureModes
open scoped ComplexInnerProductSpace Topology ContDiff
namespace UV.CellSpectrum

set_option maxHeartbeats 1500000

variable (D : ChordFrame) {a : ℝ} (ha : 0 < a) (F : UV.BoundedHop.Field)
  (q : Finset WholeIndex) (m : ℝ)

theorem section_entry_jet (i j : q) (l : ℕ) :
    iteratedDeriv l (fun t => sectionMatrix D ha F q m t i j) 0 =
      (if l = 0 then (1 : Matrix q q ℂ) i j else 0) +
        (m:ℂ)⁻¹ * ⟪spinBasis D 4 i.val,jetOp D.basis ha F l 0 (spinBasis D 4 j.val)⟫ := by
  let d := spinBasis D 4
  let L := ((entryFunctional i.val j.val).comp
    (ContinuousLinearMap.snd ℂ ℂ (HSKernel WholeIndex))).restrictScalars ℝ
  have he (k : ℕ) :
      iteratedDeriv k (L ∘ jetTable D.basis ha F d m 0) 0 =
        (m:ℂ)⁻¹ * ⟪d i.val,jetOp D.basis ha F k 0 (d j.val)⟫ := by
    rw [linear_derivative L (table_smooth D.basis ha F d m).1,(table_smooth D.basis ha F d m).2]
    rfl
  change iteratedDeriv l (fun t => (1 : Matrix q q ℂ) i j +
    (L ∘ jetTable D.basis ha F d m 0) t) 0 = _
  cases l with
  | zero =>
    rw [if_pos rfl,iteratedDeriv_zero]
    exact congrArg ((1 : Matrix q q ℂ) i j + ·) (he 0)
  | succ l =>
    rw [iteratedDeriv_const_add (Nat.succ_pos _),if_neg (Nat.succ_ne_zero _),zero_add]
    exact he _

end UV.CellSpectrum