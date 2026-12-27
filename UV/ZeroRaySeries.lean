import UV.ZeroRayDifference
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Termwise differentiation on a common open window. In particular
this gives right jets at the origin by extending the positive ray. -/

noncomputable section
open Filter Set
open scoped Topology
namespace UV.RayDifference

theorem series_good {I : Type*} {n : ℕ} {f : I → ℝ → ℝ} {u : I → ℝ}
    (hu : Summable u) (hf : ∀ i, Good n (f i) (u i)) :
    Good n (fun x => ∑' i, f i x) (∑' i, u i) := by
  induction n generalizing f with
  | zero =>
    intro x hx
    have hi := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i x))
      (fun i => value (hf i) x hx) hu
    exact (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum (fun i => value (hf i) x hx) hu)
  | succ n ih =>
    have hb := ih (f := f) (fun i => truncate (hf i))
    choose g hd hg using fun i => (hf i).2
    refine ⟨value hb, (fun t => ∑' i, g i t), ?_, ih hg⟩
    intro x hx
    have hs : Summable (fun i => f i x) := Summable.of_norm_bounded hu
      (fun i => value (hf i) x hx)
    exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hd
      (fun i y hy => value (hg i) y hy) hx hs hx

theorem good_derivative {f : ℝ → ℝ} {u x : ℝ} {n : ℕ} (hf : Good n f u)
    (hx : x ∈ window) (j : ℕ) (hj : j ≤ n) : |iteratedDeriv j f x| ≤ u := by
  induction j generalizing n f with
  | zero => simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using value hf x hx
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨_,g,hd,hg⟩ := hf
      have he : deriv f =ᶠ[𝓝 x] g := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact (hd y hy).deriv
      rw [iteratedDeriv_succ', he.iteratedDeriv_eq j]
      exact ih hg (by omega)

end UV.RayDifference
