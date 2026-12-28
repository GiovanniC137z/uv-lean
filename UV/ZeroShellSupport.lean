import UV.ZeroShellStrong
import UV.ZeroShellDispersion
import Mathlib.MeasureTheory.Integral.Prod

/-! The joint translation spectrum is confined to the positive cone with its mass gap. This is the Fourier test characterization on all matrix coefficients, including arbitrary superpositions of velocities and channels. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 1800000

open scoped InnerProductSpace

def Kills (gap : ℝ) (g : W → ℂ) :=
  ∀ k, Above gap k → (∫ a,g a*Complex.exp ((form a k:ℂ)*Complex.I))=0

theorem scalar_form (a k : W) (r : ℝ) :
    form a (r • k) = form a k*r := by
  simpa only [one_smul,one_mul,mul_comm r] using form_scale 1 r a k

theorem pair_meas {E X : Type} [NormedAddCommGroup E] (T : ℝ → E → E)
    (ht : Continuous (fun p : ℝ × E => T p.1 p.2)) [MeasurableSpace X]
    {μ : Measure X} {h : X → ℝ} {u : X → E}
    (hh : AEStronglyMeasurable h μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => T (h x) (u x)) μ := by
  have hw := ht.comp_aestronglyMeasurable (hh.prodMk hu)
  exact hw

theorem character_meas {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {t : ℝ} (D : Massive E t)
    [MeasurableSpace X] {μ : Measure X} {h : X → ℝ} {u : X → E}
    (hh : AEStronglyMeasurable h μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => D.U (h x) (u x)) μ :=
  pair_meas (fun t x => D.U t x) D.action_cont hh hu

variable {gap : ℝ} (D : Massive Internal gap) {g : W → ℂ} (hg : Integrable g)
  (hk : Kills gap g) (f h : Packets)

include hg

theorem Massive.matrix_int :
    Integrable (fun p : W × Vel => g p.1*⟪h p.2,D.U (form p.1 p.2.val) (f p.2)⟫_ℂ)
      (volume.prod shellMeasure) := by
  have hc : Continuous (fun p : W × Vel => form p.1 p.2.val) :=
    form_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hi := hg.norm.mul_prod (pairing_bound h f)
  apply hi.mono'
  · exact hg.aestronglyMeasurable.comp_fst.mul ((Lp.memLp h).1.comp_snd.inner
      (𝕜:=ℂ) (character_meas D (u:=fun p : W × Vel => f p.2)
        hc.aestronglyMeasurable (Lp.memLp f).1.comp_snd))
  filter_upwards with p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜:=ℂ) _ _).trans_eq
    (by rw [D.isometry])) (norm_nonneg _)

include hk

theorem Massive.fiber_killed (v : Vel) (x : Internal) :
    (∫ a,g a • D.U (form a v.val) x)=0 := by
  have hc : Continuous (fun a => form a v.val) := form_cont.comp (continuous_id.prodMk continuous_const)
  apply D.positive_spectrum hg hc.aestronglyMeasurable _ x
  intro r hr
  simpa only [scalar_form] using hk _ (shell_above D.pos v hr)

theorem Massive.future_joint :
    (∫ a,g a*⟪h,D.act a standard f⟫_ℂ)=0 := by
  have he (a : W) : g a*⟪h,D.act a standard f⟫_ℂ =
      ∫ v,g a*⟪h v,D.U (form a v.val) (f v)⟫_ℂ ∂shellMeasure := by
    rw [integral_const_mul,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [D.trans_eval a f] with v hv
    rw [hv]
  simp_rw [he]
  rw [integral_integral_swap (f:=fun a v => g a*⟪h v,D.U (form a v.val) (f v)⟫_ℂ)
    (D.matrix_int hg f h)]
  have hz (v : Vel) : (∫ a,g a*⟪h v,D.U (form a v.val) (f v)⟫_ℂ)=0 := by
    have hc : Continuous (fun a => form a v.val) :=
      form_cont.comp (continuous_id.prodMk continuous_const)
    simp_rw [←inner_smul_right]
    rw [integral_inner (D.orbit_int hg hc.aestronglyMeasurable _),
      D.fiber_killed hg hk,inner_zero_right]
  simp_rw [hz,integral_zero]

end UV.MassShell