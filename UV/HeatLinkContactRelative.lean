import UV.HeatLinkContactScale
import UV.HeatLinkContactReal
import UV.HeatLinkContactFredholm

/-! Optimize the complex perturbation radius as σ³/(1+J). Both the background in the cross trace and the marked contacts are then controlled without a uniform bound on the determinant itself as σ tends to zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
open UV.CriticalWilson UV.CellSpectrum
variable {D : ChordFrame} {σ : ℝ} (hs : 0 < σ) (m e : ℝ)
variable {N : ℕ} {J : ℝ}

theorem relative (u : σ ≤ 1) (j : 0 ≤ J) (n : ℕ)
    (a : Bounded D hs m e (n+2) J) :
    Book (rate σ e) n (fun x =>
      charge (n+1) (J*(1+J)) * (Real.exp 2 * weight D hs m e x)) (weight D hs m e) := by
  let A := σ^3/(1+J)
  have pa : 0 < A := by unfold A; positivity
  have la : A ≤ 1 := by
    unfold A
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ hs.le u).trans (le_add_of_nonneg_right j)
  have h (x : Connection D.basis) : ‖source D hs m e [] x‖ ≤ J/σ^3 := by
    simpa only [scale,List.map_nil,List.prod_nil,List.length_nil,mul_one,pow_zero] using
      a [] (by simp) x
  have p : A*(J/σ^3) ≤ 1 := by
    unfold A
    field_simp
    linarith
  have d (B : Connection D.basis) : Along (source D hs m e []) B :=
    (source_next D hs m e [] B).2
  have bd (B : Connection D.basis) : Book (rate σ e) (n+1)
      (fun _ => A*(J*(1+J))*rate σ e B) (diff (source D hs m e []) B) := by
    rw [(source_next D hs m e [] B).1]
    apply (advance hs m e u j a (n+1) [B] (by simp)).mono (rate_nn hs e)
    intro x
    simp only [scale,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      List.length_cons,List.length_nil,zero_add,pow_one,A,rate]
    apply le_of_eq
    field_simp
  have g := (fredholm (rate_nn hs e) pa la (mul_nonneg j (by positivity)) h p
    (source_skew D hs m e) d bd).real_part
  have pos (x : Connection D.basis) : 0 ≤ weight D hs m e x :=
    zero_le_one.trans (positive D hs m e x)
  simpa only [Function.comp_apply,determinant_eq,Complex.ofReal_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (pos _)] using g


end UV.SlabPhoton.Contact
