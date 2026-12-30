import UV.NeutralBessel

/-! Free one-dimensional Gaussian and its derivatives. The fixed
normalizing integral is kept outside the kernel. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

def G (t x y : ℝ) := exp (-(x-y)^2/(4*t)) / √t
def slopeX (t x y : ℝ) := -(x-y)/(2*t)
def slopeT (t x y : ℝ) := (x-y)^2/(4*t^2) - 1/(2*t)
def z (t x y : ℝ) := x*y/(2*t)

theorem G_pos {t : ℝ} (ht : 0<t) (x y : ℝ) : 0<G t x y := by
  unfold G
  positivity

theorem z_pos {t x y : ℝ} (ht : 0<t) (hx : 0<x) (hy : 0<y) : 0<z t x y :=
  div_pos (mul_pos hx hy) (by positivity)

theorem G_t {t : ℝ} (ht : 0<t) (x y : ℝ) :
    HasDerivAt (fun s => G s x y) (G t x y*slopeT t x y) t := by
  have h := hasDerivAt_id' t
  have h₁ := (hasDerivAt_const t (-(x-y)^2)).div (h.const_mul 4)
    (by dsimp; positivity)
  have hs := sqrt_pos.mpr ht
  convert h₁.exp.div (h.sqrt ht.ne') hs.ne' using 1
  simp only [Pi.div_apply,G,slopeT]
  field_simp
  rw [sq_sqrt ht.le]
  ring

theorem G_x {t : ℝ} (_ht : 0<t) (x y : ℝ) :
    HasDerivAt (fun r => G t r y) (G t x y*slopeX t x y) x := by
  have h := hasDerivAt_id' x
  convert (((((h.sub_const y).pow 2).neg).div_const (4*t)).exp).div_const (√t) using 1
  simp only [G,slopeX,Pi.neg_apply,Pi.pow_apply]
  ring

theorem slopeX_x (t x y : ℝ) :
    HasDerivAt (fun r => slopeX t r y) (-1/(2*t)) x :=
  ((hasDerivAt_id' x).sub_const y).neg.div_const _

theorem z_x (t x y : ℝ) :
    HasDerivAt (fun r => z t r y) (y/(2*t)) x := by
  simpa only [one_mul] using ((hasDerivAt_id' x).mul_const y).div_const (2*t)

theorem z_t {t : ℝ} (ht : 0<t) (x y : ℝ) :
    HasDerivAt (fun u => z u x y) (-z t x y/t) t := by
  convert (hasDerivAt_const t (x*y)).div ((hasDerivAt_id' t).const_mul 2)
    (by dsimp; positivity) using 1
  unfold z
  field_simp
  ring

end UV.NeutralGaussian
