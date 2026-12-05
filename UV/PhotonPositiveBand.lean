import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-! An occupied compact band forces a logarithmic radial cost at any residue
variation. Comparing X and 2X avoids assuming finite total spectral mass. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace UV.PhotonSewing

/-- A pointwise inverse-momentum lower bound precludes an integrable UV tail. -/
theorem not_integrable_of_inverse_tail {F : ℝ→ℝ} {c R : ℝ} (hc : 0<c) (hR : 0<R)
    (lower : ∀ X>R,c/X≤F X) : ¬IntegrableOn F (Ioi R) := by
  intro hi
  have hbad : IntegrableOn (fun X : ℝ => X^(-1:ℝ)) (Ioi R) := by
    apply (hi.div_const c).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hx
    have hp := hR.trans hx
    rw [rpow_neg_one,Real.norm_of_nonneg (inv_pos.mpr hp).le,le_div_iff₀ hc]
    simpa [div_eq_mul_inv,mul_comm] using lower X hx
  have := (integrableOn_Ioi_rpow_iff hR).mp hbad
  linarith

def scaled (σ : Measure ℝ) (δZ X : ℝ) := δZ+∫ s,X/(X+s) ∂σ

variable {σ : Measure ℝ}
private theorem band_increment (hs : ∀ᵐ s ∂σ,0≤s)
    (hi : ∀ X>0,Integrable (fun s => X/(X+s)) σ) {l r : ℝ} (hl : 0<l)
    (finite : σ (Icc l r)≠⊤) (δZ : ℝ) {X : ℝ} (hx : 0<X) (hr : r≤X) :
    σ.real (Icc l r)*l/(6*X)≤scaled σ δZ (2*X)-scaled σ δZ X := by
  let k := fun s : ℝ => (2*X)/(2*X+s)-X/(X+s)
  have two : 0<2*X := by linarith
  have hk : Integrable k σ := (hi _ two).sub (hi _ hx)
  have val (s : ℝ) (h : 0≤s) : k s=X*s/((2*X+s)*(X+s)) := by
    have := add_pos_of_pos_of_nonneg two h
    have := add_pos_of_pos_of_nonneg hx h
    dsimp [k]; field_simp; ring
  have pos : 0 ≤ᵐ[σ] k := hs.mono fun s h => by
    rw [val s h]; positivity
  have bnd : ∀ᵐ s ∂σ.restrict (Icc l r),l/(6*X)≤k s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
    have sp := hl.trans_le h.1
    have sx := h.2.trans hr
    rw [val s sp.le,div_le_div_iff₀ (by positivity) (by positivity)]
    have bound : (2*X+s)*(X+s) ≤ (3*X)*(2*X) := by gcongr <;> linarith
    calc l*((2*X+s)*(X+s)) ≤ l*((3*X)*(2*X)) := mul_le_mul_of_nonneg_left bound hl.le
         _ ≤ X*s*(6*X) := by nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sq_nonneg X)]
  have integrated := integral_mono_ae (integrableOn_const (C:=l/(6*X)) finite (by simp))
    hk.integrableOn bnd
  rw [setIntegral_const,smul_eq_mul] at integrated
  have final := integrated.trans (setIntegral_le_integral hk pos)
  have diff : (∫ s,k s ∂σ)=scaled σ δZ (2*X)-scaled σ δZ X := by
    rw [scaled,scaled,show (∫ s,k s ∂σ)=_ from integral_sub (hi _ two) (hi _ hx)]
    ring
  rw [←diff]; simpa only [mul_div_assoc] using final

/-- The relative change XδD cannot have a finite four-dimensional squared
radial integral in the presence of a nonzero positive massive band, for
any constant change to the massless residue. -/
theorem massive_band_obstruction (hs : ∀ᵐ s ∂σ,0≤s)
    (hi : ∀ X>0,Integrable (fun s => X/(X+s)) σ) {l r : ℝ} (hl : 0<l)
    (band : 0<σ.real (Icc l r)) (δZ : ℝ) :
    ∃ R≥1, ∃ c>0, ∀ X>R, c/X≤X*(scaled σ δZ X)^2 := by
  have finite : σ (Icc l r)≠⊤ := by intro h; simp [Measure.real,h] at band
  have mono {X Y : ℝ} (hx : 0<X) (xy : X≤Y) : scaled σ δZ X≤scaled σ δZ Y := by
    apply add_le_add_left
    apply integral_mono_ae (hi _ hx) (hi _ (hx.trans_le xy))
    filter_upwards [hs] with s h
    rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hx h) (add_pos_of_pos_of_nonneg (hx.trans_le xy) h)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr xy) h]
  by_cases positive : ∃ Y>0, 0<scaled σ δZ Y
  · obtain ⟨Y,hy,hp⟩ := positive
    refine ⟨max 1 Y,le_max_left ..,(scaled σ δZ Y)^2,sq_pos_of_pos hp,?_⟩
    intro X hx
    have x1 := (le_max_left 1 Y).trans hx.le
    have bound := pow_le_pow_left₀ hp.le (mono hy ((le_max_right 1 Y).trans hx.le)) 2
    exact (div_le_self (sq_nonneg _) x1).trans (bound.trans (le_mul_of_one_le_left (sq_nonneg _) x1))
  · push_neg at positive
    let d := σ.real (Icc l r)*l/6
    have dp : 0<d := by dsimp [d]; positivity
    refine ⟨max 1 r,le_max_left ..,d^2,sq_pos_of_pos dp,?_⟩
    intro X hx
    have xp : 0<X := zero_lt_one.trans_le ((le_max_left 1 r).trans hx.le)
    have inc := band_increment hs hi hl finite δZ xp ((le_max_right 1 r).trans hx.le)
    have lo : d/X≤ -scaled σ δZ X := by
      rw [show d/X=σ.real (Icc l r)*l/(6*X) by dsimp [d]; ring]
      linarith [positive (2*X) (by positivity)]
    have sq := pow_le_pow_left₀ (div_nonneg dp.le xp.le) lo 2
    calc d^2/X = X*(d/X)^2 := by field_simp
         _ ≤ X*(-scaled σ δZ X)^2 := mul_le_mul_of_nonneg_left sq xp.le
         _ = _ := by ring

theorem no_finite_sewn_ring (hs : ∀ᵐ s ∂σ,0≤s)
    (hi : ∀ X>0,Integrable (fun s => X/(X+s)) σ) {l r : ℝ} (hl : 0<l)
    (band : 0<σ.real (Icc l r)) (δZ M₄ : ℝ) (A : ℝ→ℝ)
    (response : ∀ X>0,(scaled σ δZ X)^2≤M₄*A X) :
    ¬IntegrableOn (fun X => X*A X) (Ioi 1) := by
  obtain ⟨R,r1,c,hc,lower⟩ := massive_band_obstruction hs hi hl band δZ
  intro h
  apply not_integrable_of_inverse_tail (F:=fun X => M₄*(X*A X)) hc (zero_lt_one.trans_le r1) _ <|
    (h.mono_set (Ioi_subset_Ioi r1)).const_mul M₄
  intro X hx
  have xp := (zero_lt_one.trans_le r1).trans hx
  calc c/X ≤ X*(scaled σ δZ X)^2 := lower X hx
       _ ≤ X*(M₄*A X) := mul_le_mul_of_nonneg_left (response X xp) xp.le
       _ = _ := by ring

end UV.PhotonSewing
