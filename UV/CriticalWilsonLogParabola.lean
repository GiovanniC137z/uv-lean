import UV.CriticalWilsonLogColumns

/-! A nonnegative twice differentiable function with bounded second derivative has a square-root bound on its first derivative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


theorem peak {u v w : ℝ → ℝ} (d : ∀ t, HasDerivAt u (v t) t)
    (e : ∀ t, HasDerivAt v (w t) t) (z : v 0 = 0) (h : ∀ t, w t ≤ 0) (s : ℝ) :
    u s ≤ u 0 := by
  have g : Antitone v :=
    antitone_of_deriv_nonpos (fun x => (e x).differentiableAt)
      (fun x => by rw [(e x).deriv]; exact h x)
  rcases le_total s 0 with a|a
  · have m : MonotoneOn u (Iic 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _)
        (fun x _ => (d x).continuousAt.continuousWithinAt)
        (fun x _ => (d x).differentiableAt.differentiableWithinAt)
      intro x hx
      rw [(d x).deriv]
      exact z.ge.trans (g (interior_subset hx : x ∈ Iic 0))
    exact m a (mem_Iic.mpr (le_refl (0:ℝ))) a
  have m : AntitoneOn u (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(d x).deriv]
    exact (g (interior_subset hx : x ∈ Ici 0)).trans z.le
  exact m (mem_Ici.mpr (le_refl (0:ℝ))) a a

theorem parabola {u v w : ℝ → ℝ} {m : ℝ} (d : ∀ t, HasDerivAt u (v t) t)
    (e : ∀ t, HasDerivAt v (w t) t) (h : ∀ t, w t ≤ 4*m^2) (s : ℝ) :
    u s ≤ u 0 + v 0*s + 2*m^2*s^2 := by
  let a := fun t => u t - (v 0*t + 2*m^2*t^2)
  let b := fun t => v t - (v 0 + 4*m^2*t)
  have f (t : ℝ) : HasDerivAt a (b t) t := by
    have l := hasDerivAt_id' t
    apply ((d t).sub ((l.const_mul (v 0)).add ((l.pow 2).const_mul (2*m^2)))).congr_deriv
    unfold b
    norm_num
    ring
  have j (t : ℝ) : HasDerivAt b (w t - 4*m^2) t := by
    simpa only [mul_one] using (e t).sub (((hasDerivAt_id' t).const_mul (4*m^2)).const_add (v 0))
  have r := peak f j (by simp [b]) (fun t => sub_nonpos.mpr (h t)) s
  simp only [a,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_zero] at r
  linarith only [r]


end UV.CriticalWilson.LogDeficit
