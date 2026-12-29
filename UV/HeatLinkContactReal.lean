import UV.HeatLinkContactBook

/-! Taking the real component preserves the mixed estimates and differentiability on each real line. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame}

theorem Book.real_part {r P : Connection b → ℝ} {n : ℕ} {f : Connection b → ℂ}
    (h : Book r n P f) :
    Book r n P (fun x => (f x).re) := by
  induction n generalizing f P with
  | zero =>
    exact fun x => by simpa only [Real.norm_eq_abs] using
      (Complex.abs_re_le_norm (f x)).trans (h.bound x)
  | succ n ih =>
    refine ⟨fun x => ?_, fun B => ?_⟩
    · simpa only [Real.norm_eq_abs] using
        (Complex.abs_re_le_norm (f x)).trans (h.bound x)
    · obtain ⟨d,a⟩ := identifies (f:=fun x => (f x).re)
        (g:=fun x => (diff f B x).re) (B:=B) (fun x t =>
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((h.step B).1 x t))
      exact ⟨a,by rw [d]; exact ih (h.step B).2⟩


end UV.SlabPhoton.Contact
