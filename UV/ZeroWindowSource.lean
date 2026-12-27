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

open UV.CellSpectrum
namespace UV.HeatLinkMaxwell

set_option maxHeartbeats 2000000

variable {a : ℝ} (ha : 0 < a) (s m : ℝ) {n : ℕ} (v w : Fin n → SpinSpace periodBasis)
    (q : Finset WholeIndex) (l : ℕ)

theorem mode_exhaustion (X : Sample) :
    Tendsto (fun S => response (cutSource ha s m v w q (truncate S X)) l) atTop
      (𝓝 (response (cutSource ha s m v w q X) l)) := by
  let A := fun Y => sectionMatrix maxwellFrame ha (fieldBound ha s Y) q m
  let U := leftTest (spinBasis maxwellFrame 4) q v
  let V := rightTest (spinBasis maxwellFrame 4) q (fun i => (m:ℂ)⁻¹ • w i)
  have he (Y) : cutSource ha s m v w q Y =
      fun t => (fromBlocks (A Y t) V (-U) 0).det :=
    funext (cut_determinant maxwellFrame ha (fieldBound ha s Y) (field_periodic s a Y) v w q m)
  simp_rw [he]
  apply anchored_response_limit U V (fun S => A (truncate S X)) (A X)
    (fun S => section_entry_smooth maxwellFrame ha (fieldBound ha s (truncate S X)) q m)
    (section_entry_smooth maxwellFrame ha (fieldBound ha s X) q m) l
  intro i j k _
  simp only [A,section_entry_jet]
  have ht := marked_limit (L:=atTop) (fun S => fieldBound ha s (truncate S X))
    (fieldBound ha s X) (fun S => truncate_weight S X a s) (field_limit X ha s)
    periodBasis ha k 0 (spinBasis maxwellFrame 4 i.val) (spinBasis maxwellFrame 4 j.val)
  exact tendsto_const_nhds.add (ht.const_mul _)

theorem transverse_exhaustion (φ : Fin 4 → SchwartzTest) (k : ℕ) (t : ℂ) :
    Tendsto (fun S => sectionMean ha s m v w φ k t l q (truncate S)) atTop
      (𝓝 (sectionMean ha s m v w φ k t l q id)) :=
  section_mean_limit ha s m v w φ k t l (q:=fun _ => q) (r:=truncate)
    truncate_meas (fun S X => truncate_weight S X a s)
    (u:=fun X => response (cutSource ha s m v w q X) l)
    (mode_exhaustion ha s m v w q l)

end UV.HeatLinkMaxwell