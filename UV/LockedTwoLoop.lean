import UV.LockedGraphRouting
import UV.TwoLoopCertificate

/-! The real two-loop certificate on the original product measure.
The extra denominator makes the printed upper bound strict at each
finite external momentum. No uniform improvement is presumed. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (diamond : Plane E)

def Plane.twoLoopDensity (p : LoopMomentum) (k : TwoLoopVariables) : ℝ :=
  let x := diamond.lineSquare k.1
  let y := diamond.lineSquare k.2
  let z := diamond.lineSquare (k.1 - k.2 + p)
  (1 + x * y^2) / ((2*π)^8 * (x*y*(1+x)^3*(1+y)^4) * (1+z))

theorem Plane.twoLoop_density_eq (p : LoopMomentum) :
    diamond.twoLoopDensity p = weightedTwoLoopRealIntegrand twoLoopSelectedWeight p := by
  funext k
  simp only [Plane.twoLoopDensity, Plane.lineSquare_norm, weightedTwoLoopRealIntegrand,
    twoLoopSelectedWeight_literal, div_div]
  ring_nf

theorem Plane.twoLoop_integral (p : LoopMomentum) :
    Integrable (diamond.twoLoopDensity p) (volume.prod volume) ∧
    (∫ k, diamond.twoLoopDensity p k ∂volume.prod volume) = twoLoopRealAmplitude p := by
  rw [diamond.twoLoop_density_eq]
  exact ⟨weightedTwoLoopRealIntegrand_integrable _ twoLoopSelectedWeight_measurable
    twoLoopSelectedWeight_integrable twoLoopSelectedWeight_nonneg p, rfl⟩

private theorem pos_integral {f : TwoLoopVariables → ℝ}
    (hi : Integrable f (volume.prod volume)) (h : ∀ᵐ k ∂volume.prod volume, 0 < f k) :
    0 < ∫ k, f k ∂volume.prod volume := by
  have hn : 0 ≤ᵐ[volume.prod volume] f := h.mono fun _ hk => hk.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  obtain ⟨k,hk,h0⟩ := (h.and hz).exists
  exact hk.ne' h0

private theorem off_routed_shell (p : LoopMomentum) :
    ∀ᵐ k : TwoLoopVariables ∂volume.prod volume,
      k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ k.1 - k.2 + p ≠ 0 := by
  have hm : MeasurableSet {k : TwoLoopVariables |
      k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ k.1 - k.2 + p ≠ 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (measurableSet_eq_fun ((measurable_fst.sub measurable_snd).add_const p)
          measurable_const).compl)
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [(countable_singleton (0 : LoopMomentum)).ae_notMem volume] with x hx
  filter_upwards [(countable_singleton (0 : LoopMomentum)).ae_notMem volume,
    (countable_singleton (x+p)).ae_notMem volume] with y hy hxy
  refine ⟨hx,hy,fun h => hxy (show y = x+p from ?_)⟩
  change x-y+p = 0 at h
  rw [←sub_eq_zero]
  convert congrArg Neg.neg h using 1 <;> abel

theorem twoLoop_strict (p : LoopMomentum) :
    0 < twoLoopRealAmplitude p ∧ twoLoopRealAmplitude p < 1 / (768 * π ^ 4) := by
  have hi := weightedTwoLoopRealIntegrand_integrable _ twoLoopSelectedWeight_measurable
    twoLoopSelectedWeight_integrable twoLoopSelectedWeight_nonneg p
  have h : ∀ᵐ k ∂volume.prod volume,
      0 < weightedTwoLoopRealIntegrand twoLoopSelectedWeight p k ∧
      weightedTwoLoopRealIntegrand twoLoopSelectedWeight p k < twoLoopSelectedWeight k := by
    filter_upwards [off_routed_shell p] with k hk
    obtain ⟨hx,hy,hz⟩ := hk
    have hw : 0 < twoLoopSelectedWeight k := by
      rw [twoLoopSelectedWeight_literal]
      positivity
    unfold weightedTwoLoopRealIntegrand
    exact ⟨by positivity, div_lt_self hw (lt_add_of_pos_right _ (by positivity))⟩
  have hs := pos_integral (twoLoopSelectedWeight_integrable.sub hi)
    (h.mono fun _ hk => sub_pos.mpr hk.2)
  simp only [Pi.sub_apply] at hs
  rw [integral_sub twoLoopSelectedWeight_integrable hi, twoLoopSelectedWeight_integral] at hs
  exact ⟨pos_integral hi (h.mono fun _ hk => hk.1), sub_pos.mp hs⟩

end UV.SectorPlane
