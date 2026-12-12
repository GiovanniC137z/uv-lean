import UV.CTPhotonEnvelope

/-! Mixed open and closed photon edges in the continuum. The sign of
each longitudinal primitive is taken at that end's incident frequency.
A closed charged component has no elementary endpoint phase. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.SectorPlane

inductive CTPhoton where
  | transverse (i j : Fin 3)
  | coulomb (l r : GradedScalarEnd)

namespace CTPhoton
variable {v a c : ℝ} (g : GradedGaugeCutoff v)

def scalar (l : GradedScalarEnd) (s : Bool) (t p : ℝ) :=
  if s then l.factor g p t else
  match l with
  | .endpoint => 0
  | .low => RootedScalarEnd.low.factor g p t
  | .longitudinal => RootedScalarEnd.longitudinal.factor g p t

def transverseEnd (s : Bool) (t p : ℝ) :=
  if s then (√(t^2+p^2))⁻¹ else min 1 (√(t^2+p^2)) / √(t^2+p^2)

def endpoint (l : Option GradedScalarEnd) (s : Bool) (t p : ℝ) :=
  match l with
  | none => transverseEnd s t p
  | some u => scalar g u s t p / p

def value (e : CTPhoton) (g : GradedGaugeCutoff v) (a : ℝ) (s d : Bool) (q : OSFourSpace) :=
  let y := orderedPhotonChart q
  let p := ‖y.2‖
  if p = 0 then 0 else
    match e with
    | .transverse i j => orderedSpatialProjector i j y.2 *
        (exp (-(2*a*p)) * (endpoint g none s y.1 p * endpoint g none d (-y.1) p))
    | .coulomb l r => exp (-(2*a*p)) * (endpoint g (some l) s y.1 p * endpoint g (some r) d (-y.1) p)

theorem measurable (e : CTPhoton) (a : ℝ) (s d : Bool) : Measurable (e.value g a s d) := by
  have y := orderedPhotonChart.measurable
  have hs : Measurable (fun q => ‖(orderedPhotonChart q).2‖) := y.snd.norm
  have f (u : Option GradedScalarEnd) (o : Bool) {t : OSFourSpace → ℝ} (ht : Measurable t) :
      Measurable (fun q => endpoint g u o (t q) ‖(orderedPhotonChart q).2‖) := by
    have hθ := g.smooth.continuous.measurable.comp ht
    cases u with
    | none =>
      cases o <;> simp only [endpoint,transverseEnd,if_true,if_false,Bool.false_eq_true] <;> fun_prop
    | some j =>
      cases j <;> cases o <;> simp only [endpoint,scalar,if_true,if_false,Bool.false_eq_true,
        GradedScalarEnd.factor,RootedScalarEnd.factor] <;> fun_prop
  have w : Measurable (fun q => exp (-(2*a*‖(orderedPhotonChart q).2‖))) :=
    (measurable_const.mul hs).neg.exp
  apply Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const
  cases e with
  | transverse i j =>
    exact ((measurable_orderedSpatialProjector i j).comp y.snd).mul
      (w.mul ((f none s y.fst).mul (f none d y.fst.neg)))
  | coulomb l r => exact w.mul ((f (some l) s y.fst).mul (f (some r) d y.fst.neg))

def loss (s : Bool) (p : ℝ) : ℝ := if s then p⁻¹ else 1

theorem loss_nn (s : Bool) {p : ℝ} (hp : 0<p) : 0≤loss s p := by
  unfold loss
  split <;> positivity

def gain (v : ℝ) := (1+2*v)+(1+v⁻¹)

theorem endpoint_bound (hv : 0<v) (l : Option GradedScalarEnd) (s : Bool)
    (t : ℝ) {p : ℝ} (hp : 0<p) :
    |endpoint g l s t p| ≤ gain v*(1+p)/(1+|t|)*loss s p := by
  have hK : 2 ≤ gain v := by unfold gain; nlinarith [inv_pos.mpr hv]
  have hn : 0 < gain v := by linarith
  cases l with
  | some j =>
    rw [endpoint,abs_div,abs_of_pos hp]
    cases s with
    | true =>
      rw [loss,if_pos rfl,←div_eq_mul_inv,scalar.eq_def,if_pos rfl]
      exact div_le_div_of_nonneg_right ((j.factor_bound g hp.le _).trans (g.end_bound hv hp.le t).2) hp.le
    | false =>
      have h (u : RootedScalarEnd) : |u.factor g p t|/p ≤ gain v*(1+p)/(1+|t|) := by
        apply (div_le_iff₀ hp).mpr
        refine (u.bound g hv hp.le t).trans ?_
        have h' := mul_le_mul_of_nonneg_left (min_le_right 1 p)
          (show 0 ≤ gain v*(1+p)/(1+|t|) by positivity)
        refine le_trans (le_of_eq ?_) h'
        unfold gain
        ring
      simp only [loss,Bool.false_eq_true,if_false,mul_one,scalar]
      cases j with
      | low => exact h .low
      | longitudinal => exact h .longitudinal
      | endpoint => simp only [abs_zero,zero_div]; positivity
  | none =>
    let Q := √(t^2+p^2)
    have hQ : 0 < Q := by unfold Q; positivity
    have ht : |t| ≤ Q := le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)
    have hq : p ≤ Q := le_sqrt_of_sq_le (by nlinarith)
    cases s with
    | true =>
      change |Q⁻¹| ≤ _ * p⁻¹
      rw [abs_of_pos (inv_pos.mpr hQ)]
      field_simp
      have h1 := mul_le_mul_of_nonneg_right hK (show 0 ≤ (1+p)*Q by positivity)
      nlinarith [mul_le_mul_of_nonneg_left ht hp.le]
    | false =>
      change |min 1 Q / Q| ≤ gain v*(1+p)/(1+|t|)*1
      rw [mul_one,abs_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hK (show 0 ≤ (1+p)*Q by positivity)
      rw [div_le_div_iff₀ hQ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 Q) (abs_nonneg t),
        min_le_right 1 Q]

end CTPhoton
end UV.SectorPlane
