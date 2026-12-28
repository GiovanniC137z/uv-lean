import UV.ZeroShellComplex
import UV.ZeroShellSmooth
import UV.ZeroShellPrincipal

/-! Regular upper boundary of the actual projected two-body resolvent. Positivity of the mass density fixes the sign of the absorptive part even after the rank-one inversion. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass Real

def transition (g : ℝ) (z : ℂ) := (g:ℂ)/(1+g*z)

theorem absorption {z : ℂ} (hz : 0<z.im) {g : ℝ} (hg : 0<g) :
    1+(g:ℂ)*z≠0 ∧ (transition g z).im < 0 := by
  have hp : 0<(1+(g:ℂ)*z).im := by simp [Complex.im_ofReal_mul,mul_pos hg hz]
  have he : 1+(g:ℂ)*z≠0 := fun h => by rw [h,Complex.zero_im] at hp;exact lt_irrefl _ hp
  refine ⟨he,?_⟩
  rw [transition,div_eq_mul_inv,Complex.im_ofReal_mul,Complex.inv_im]
  exact mul_neg_of_pos_of_neg hg (div_neg_of_neg_of_pos (neg_neg_of_pos hp)
    (Complex.normSq_pos.mpr he))

variable {m L w s : ℝ} (hL : 0<L) (hw : 0<w) (hs : 4*m^2<s)

include hL hw hs

theorem regular_boundary :
    ∃ z : ℂ,Tendsto (twoCompression L m w s) (𝓝[>] 0) (𝓝 z) ∧
      z.im = π * massDensity L m w s ∧ 0<z.im := by
  let f := fun D => massDensity L m w (D+s)
  have hc : Continuous f := (density_cont L m w).comp (continuous_id.add continuous_const)
  have hd : DifferentiableAt ℝ f 0 := by
    have h : DifferentiableAt ℝ (massDensity L m w) (0+s) := by
      rw [zero_add];exact density_diff hL hs w
    exact h.comp 0 ((differentiableAt_fun_id (𝕜:=ℝ) (x:=(0:ℝ))).add_const s)
  have hi : Integrable f := by
    apply Integrable.of_integral_ne_zero
    exact ((integral_add_right_eq_self (massDensity L m w) s (μ:=volume)).trans
      (density_normal hL m w)).trans_ne hw.ne'
  obtain ⟨C,hC⟩ := density_bound hL m w
  have hr := local_pv_limit hc hd hi
  have him := pole_poisson_test_limit hc C (fun d => hC (d+s))
  rw [show f 0=massDensity L m w s by simp [f]] at him
  have ht := hr.ofReal.add (him.ofReal.mul_const Complex.I)
  refine ⟨_,ht.congr' ?_,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε he
    obtain ⟨h₁,h₂⟩ := compression_pair hL m w s (show 0<ε from he)
    dsimp only [f]
    rw [←h₁,←h₂,Complex.re_add_im]
  · simp
  · simpa using mul_pos Real.pi_pos (density_pos hL hs hw)

theorem nonzero_absorption {g : ℝ} (hg : 0<g) :
    ∃ a : ℂ,Tendsto (fun ε => transition g (twoCompression L m w s ε))
      (𝓝[>] 0) (𝓝 a) ∧ a.im<0 := by
  obtain ⟨z,ht,_,hp⟩ := regular_boundary hL hw hs
  obtain ⟨he,h⟩ := absorption hp hg
  exact ⟨_,tendsto_const_nhds.div (tendsto_const_nhds.add (ht.const_mul (g:ℂ))) he,h⟩

end UV.MassShell