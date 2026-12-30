import UV.ChargedResolventBarrier

/-! Regular half-line Bessel profile for the neutral inverse-square heat.
The removable singularity is filled by the derivative at the origin. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

def D (q : ℝ) := q - 1 + (q+1)*exp (-2*q)
def E (q : ℝ) := 1 - (2*q+1)*exp (-2*q)
def B := dslope D 0
def B₁ (q : ℝ) := (E q-B q)/q

theorem D_der (q : ℝ) : HasDerivAt D (E q) q := by
  have h := hasDerivAt_id' q
  convert (h.sub_const 1).add ((h.add_const 1).mul ((h.const_mul (-2)).exp)) using 1
  unfold E
  ring

theorem E_der (q : ℝ) : HasDerivAt E (4*q*exp (-2*q)) q := by
  have h := hasDerivAt_id' q
  convert ((((h.const_mul 2).add_const 1).mul ((h.const_mul (-2)).exp))).const_sub 1 using 1
  ring

@[simp] theorem D_zero : D 0=0 := by simp [D]
@[simp] theorem E_zero : E 0=0 := by simp [E]
@[simp] theorem B_zero : B 0=0 := by rw [B,dslope_same,(D_der _).deriv,E_zero]

theorem B_cont : Continuous B := by
  rw [continuous_iff_continuousAt]
  intro q
  rcases eq_or_ne q 0 with h|h
  · subst q
    exact continuousAt_dslope_same.mpr (D_der 0).differentiableAt
  exact (continuousAt_dslope_of_ne h).mpr (D_der q).continuousAt

theorem B_eq {q : ℝ} (hq : q≠0) : B q = D q/q := by
  rw [B,dslope_of_ne _ hq,slope_def_field,D_zero,sub_zero,sub_zero]

theorem B_der {q : ℝ} (hq : q≠0) : HasDerivAt B (B₁ q) q := by
  have h := (D_der q).div (hasDerivAt_id' q) hq
  have he : (E q*q-D q*1)/q^2=B₁ q := by rw [B₁,B_eq hq];field_simp
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hq] with x hx
  exact B_eq hx

theorem B₁_der {q : ℝ} (hq : q≠0) :
    HasDerivAt B₁ (2*B q/q^2-2*B₁ q) q := by
  have h := ((E_der q).sub (B_der hq)).div (hasDerivAt_id' q) hq
  convert h using 1
  simp only [Pi.sub_apply,B₁,B_eq hq,E,D]
  field_simp
  ring

theorem B_one : Tendsto B atTop (𝓝 1) := by
  have h : Tendsto (fun q : ℝ => exp (-2*q)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
  have e := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub
    (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have e' := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).add
    (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have g := e.add (e'.mul h)
  norm_num at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [B_eq hq.ne',D]
  field_simp

end UV.NeutralGaussian
