import UV.ChargedDiagonalSharp
import UV.ExpandedNormalWordHeatAssembly

/-! Relate the normalized classical witnesses to any spectral package
for the literal radial operators used by the cyclic heat words. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

open private UV.ChargedBridge.scale_mode from UV.ChargedRadialBasis

theorem identify (J : AngularCharge) (d : RadialGreenBasis (greenOperator (angularScale_pos J))) :
    ∃ b : ChargedBasis J, (data b).heatKernel =
      (chargedRadialHeatData (angularScale_pos J) d.basis d.eigenvalue d.eigenvector).heatKernel := by
  classical
  let hc := angularScale_pos J
  have hn (i : d.index) : d.eigenvalue i ≠ 0 :=
    (greenOperator_eigenvalue_pos hc (d.basis.orthonormal.ne_zero i) (d.eigenvector i)).ne'
  choose u g hC hz h1 hfu hdu hdg using fun i =>
    greenOperator_classical_mode hc (hn i) (d.basis i) (d.eigenvector i)
  let b : ChargedBasis J :=
    ⟨d.index,d.basis,fun i => (d.eigenvalue i)⁻¹,u,g,fun i => UV.ChargedBridge.scale_mode.mp
      ⟨(hC i).continuousOn,hz i,h1 i,hdu i,hdg i,by
        rw [radial_norm (d.basis i) (u i) (hfu i),d.basis.orthonormal.norm_eq_one i,one_pow]⟩,
      hfu,fun i => by simpa only [inv_inv] using d.eigenvector i⟩
  refine ⟨b,?_⟩
  simp only [data,b,inv_inv]

theorem from_spectra (S : NormalWordSpectra) {j : ℤ} (hj : j ≠ 0) :
    ∃ b : ChargedBasis ⟨j,hj⟩, modeHeatKernel S j = (data b).heatKernel := by
  obtain ⟨b,hb⟩ := identify ⟨j,hj⟩ (S.charged ⟨j,hj⟩)
  refine ⟨b,?_⟩
  funext t r s
  change (S.modePackage j).2.heatKernel t r s = _
  rw [S.modePackage_nonzero j hj,hb]
  rfl

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

theorem row_integrable {ι : Type*} (d : RadialHeatData ι) {t : ℝ} (ht : 0<t) (r : ℝ)
    (f : RealRadialL2) :
    Integrable (fun s => d.heatKernel t r s*f s) radialMeasure := by
  obtain ⟨M,_,hM⟩ := d.heatKernel_uniform ht
  have hm : Measurable (d.heatKernel t r) :=
    (d.heatKernel_continuous ht).measurable.comp (f:=fun s : ℝ => (r,s))
      (measurable_const.prodMk measurable_id)
  exact ((Lp.memLp f).integrable (by norm_num)).bdd_mul' hm.aestronglyMeasurable
    (.of_forall fun s => hM r s)

theorem kernel_antitone {J K : AngularCharge} (b : ChargedBasis J) (c : ChargedBasis K)
    (hk : angularScale J ≤ angularScale K) {t : ℝ} (ht : 0<t) :
    ∀ r∈Ioc (0:ℝ) 1, ∀ s∈Ioc (0:ℝ) 1,
      (data c).heatKernel t r s ≤ (data b).heatKernel t r s := by
  let d := data b
  let e := data c
  let T := d.heat t - e.heat t
  have hT : ∀ f, nonnegativeRadial f → nonnegativeRadial (T f) :=
    UV.RadialHeatOrder.charged_heat_order (angularScale_pos J) (angularScale_pos K) hk
      b.basis (fun i => (b.energy i)⁻¹) b.eigen c.basis (fun i => (c.energy i)⁻¹) c.eigen ht
  obtain ⟨M,_,hM⟩ := d.heatKernel_uniform ht
  obtain ⟨N,_,hN⟩ := e.heatKernel_uniform ht
  have h := UV.ExpandedPositiveRadialKernel.continuous_kernel_nonnegative T hT
    (fun r s => d.heatKernel t r s - e.heatKernel t r s)
    ((d.heatKernel_continuous ht).sub (e.heatKernel_continuous ht))
    (M+N) (fun r s => (norm_sub_le _ _).trans (add_le_add (hM r s) (hN r s)))
    (fun f => by
      filter_upwards [d.heatKernel_realization ht f,e.heatKernel_realization ht f,
        Lp.coeFn_sub (d.heat t f) (e.heat t f)] with r hd he hs
      change (d.heat t f-e.heat t f) r = _
      simp only [sub_mul,integral_sub (row_integrable d ht r f) (row_integrable e ht r f),
        hs,Pi.sub_apply,hd,he])
  exact fun r hr s hs => sub_nonneg.mp (h r hr s hs)

theorem antitone (S : NormalWordSpectra) {j k : ℤ} (hj : j ≠ 0) (hk : k ≠ 0)
    (hle : |j|≤|k|) {t r s : ℝ} (ht : 0<t) (hr : r∈Ioc 0 1) (hs : s∈Ioc 0 1) :
    modeHeatKernel S k t r s ≤ modeHeatKernel S j t r s := by
  obtain ⟨b,hb⟩ := from_spectra S hj
  obtain ⟨c,hc⟩ := from_spectra S hk
  rw [hb,hc]
  exact kernel_antitone b c (div_le_div_of_nonneg_right
    (by change |(j:ℝ)|≤|(k:ℝ)|;exact_mod_cast hle) (by norm_num)) ht r hr s hs

end UV.AngularWord
