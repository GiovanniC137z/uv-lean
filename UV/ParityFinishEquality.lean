import UV.ParityFinishOptical

/-! Full-rank saturation. Changes of variables are made after exchanging
the null sets in both the energy and Feynman variables. This also treats
isolated shell zeros and phase values defined only almost everywhere. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Real Filter
open scoped Topology
namespace UV.ParityFinish

private theorem scale_ae {P : ℝ → Prop}
    (h : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), P v) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)), P (a*S) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at h ⊢
  filter_upwards [(quasiMeasurePreserving_smul volume ha.ne').ae h] with S hs
  exact fun hS => hs (mul_pos ha hS)

private theorem transfer_ae {P : ℝ → Prop} (hp : MeasurableSet {x | P x}) :
    (∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), P v) ↔
    (∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1),
      P (parityFeynman u*S)) := by
  have hs : MeasurableSet {x : ℝ×ℝ | P (parityFeynman x.2*x.1)} :=
    hp.preimage (show Measurable (fun x : ℝ×ℝ => parityFeynman x.2*x.1) by
      unfold parityFeynman; fun_prop)
  rw [Measure.ae_ae_comm (p:=fun S u => P (parityFeynman u*S)) hs]
  constructor
  · intro h
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact scale_ae h (parity_feynman_bounds hu).1
  · intro h
    have hμ : NeZero (volume.restrict (Ioo (0:ℝ) 1)) := by
      constructor
      intro hz
      have ht := congrArg (fun μ : Measure ℝ => μ Set.univ) hz
      simp [Real.volume_Ioo] at ht
    obtain ⟨u,hu,hs⟩ := ((ae_restrict_mem measurableSet_Ioo).and h).exists
    have hpos := (parity_feynman_bounds hu).1
    simpa only [mul_inv_cancel_left₀ hpos.ne'] using scale_ae hs (inv_pos.mpr hpos)

theorem saturation {b : ℝ → ℝ} {n : ℕ} {m : ℝ}
    (hb : Measurable b) (hN : ∀ v, |b v| ≤ n)
    (hcap : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), b v ≤ (n:ℝ)*step m v)
    (hh : Includes b m n) :
    ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), b v = (n:ℝ)*step m v := by
  have hv := (measurable_const (a:=(n:ℝ))).mul (step_measurable m)
  have hle := (transfer_ae (P:=fun x => b x ≤ (n:ℝ)*step m x)
    (measurableSet_le hb hv)).mp hcap
  apply (transfer_ae (P:=fun x => b x = (n:ℝ)*step m x) (measurableSet_eq_fun hb hv)).mpr
  filter_upwards [hh,hle] with S ht hs
  let f := fun u => (n:ℝ)*(parityFeynman u*step m (parityFeynman u*S)) -
    parityFeynman u*b (parityFeynman u*S)
  have hi : IntegrableOn f (Ioo 0 1) :=
    ((cut_int S (step_measurable m) (step_abs m)).const_mul _).sub (cut_int S hb hN)
  have hp : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f := by
    filter_upwards [hs,ae_restrict_mem measurableSet_Ioo] with u hc hu
    change 0 ≤ _ - _
    rw [mul_left_comm (n:ℝ)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hc (parity_feynman_bounds hu).1.le)
  have hzero : (∫ u in Ioo 0 1, f u) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hp)
    unfold f
    rw [integral_sub ((cut_int S (step_measurable m) (step_abs m)).const_mul _)
      (cut_int S hb hN),integral_const_mul]
    exact sub_nonpos.mpr ht
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp hzero
  filter_upwards [hz,ae_restrict_mem measurableSet_Ioo] with u he hu
  have hp' := (parity_feynman_bounds hu).1
  apply mul_left_cancel₀ hp'.ne'
  rw [mul_left_comm]
  exact (sub_eq_zero.mp he).symm

theorem full_rank {n : ℕ} {G : Covariance n} {m : ℝ}
    (A : Atom G m n) (hm : 0 < m) (f : ℝ → ℂ) (h : Optical A f)
    (hgap : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), v ≤ m^2 → G.phase v ≤ 0) :
    ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), G.phase v = (n:ℝ)*step m v := by
  apply saturation G.measurable G.bound _ (optical_includes A hm f h)
  filter_upwards [hgap] with v hv
  by_cases h : m^2 < v
  · simpa [step,h] using (abs_le.mp (G.bound v)).2
  · simpa [step,h] using hv (le_of_not_gt h)

end UV.ParityFinish
