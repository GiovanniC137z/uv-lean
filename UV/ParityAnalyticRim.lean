import UV.ParityAnalyticPanel

/-! Null sets in the spectral variable remain null for almost
every shell and almost every fraction. The exceptional set of
the vertical limit need not be Borel. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
theorem fraction_transfer {P : ℝ → Prop} (h : ∀ᵐ x,P x) :
    ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)),∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1),
      P (parityFeynman u*S) := by
  obtain ⟨T,hs,hm,ht⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hb : ∀ᵐ x : ℝ,x∉T := by simpa [ae_iff] using ht
  have hj : MeasurableSet {p : ℝ×ℝ | parityFeynman p.2*p.1∉T} :=
    hm.compl.preimage (show Measurable (fun p : ℝ×ℝ => parityFeynman p.2*p.1) by
      unfold parityFeynman; fun_prop)
  have hh : ∀ᵐ S : ℝ,∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1), parityFeynman u*S∉T := by
    rw [Measure.ae_ae_comm (p:=fun S u => parityFeynman u*S∉T) hj]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (quasiMeasurePreserving_smul volume (parity_feynman_bounds hu).1.ne').ae hb
  filter_upwards [ae_restrict_of_ae hh] with S hS
  filter_upwards [hS] with u hu
  exact of_not_not (fun hP => hu (hs hP))

theorem inward {h : ℝ} (hh : 0<h) :
    Tendsto (fun y : ℝ => h*y) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((show ContinuousAt (fun y : ℝ => h*y) 0 by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact mul_pos hh hy

variable {n : ℕ} (G : Covariance n) (hg : Holomorphic G) {a y : ℝ}
include hg

theorem rim_identity (ha : 0<a) (hy : 0<y) (S : ℝ) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    (panel G.phase a (rim (-S) y) u).im=
      -Real.pi*(parityFeynman u*G.interior (parityFeynman u*S) (parityFeynman u*y)) := by
  have hh := (parity_feynman_bounds hu).1
  have he : (parityFeynman u:ℂ)*rim (-S) y=rim (-(parityFeynman u*S)) (parityFeynman u*y) :=
    by simp [rim];ring
  have hz : 0<(rim (-(parityFeynman u*S)) (parityFeynman u*y)).im :=
    by simpa [rim] using mul_pos hh hy
  rw [panel_scale G.phase _ _ hu,he,←Complex.ofReal_mul,mul_im,ofReal_im,zero_mul,add_zero,
    ofReal_re,physical_im G hg (mul_pos hh ha) hz]
  simp only [paritySymbol,rim,add_re,add_im,ofReal_re,ofReal_im,mul_im,mul_re,I_im,I_re,
    mul_zero,add_zero,sub_zero,mul_one,zero_add,neg_neg,Covariance.interior]
  field_simp
  <;> ring

end UV.ParityFinish
