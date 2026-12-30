import UV.CTPhotonEnvelope

/-! The root edges after the marked tree contraction. This proof keeps
the total fixed and permits different measurable edge majorants. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.SectorPlane
namespace RootYoung
local notation "E" => OSFourSpace

def fold (f : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => f 0
  | n+1 => fun x => ∫ y, f (n+1) y * fold f n (x-y)

theorem fold_meas {f : ℕ → E → ℝ} (hm : ∀ j,Measurable (f j)) (n : ℕ) :
    Measurable (fold f n) := by
  induction n with
  | zero => exact hm _
  | succ n ih =>
    have h : Measurable (fun z : E × E => f (n+1) z.2 * fold f n (z.1-z.2)) :=
      ((hm _).comp measurable_snd).mul (ih.comp (measurable_fst.sub measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem majorized {g p : E → ℝ} {B : ℝ} (hg : Measurable g)
    (hp : Integrable p) (hd : ∀ y, ‖g y‖ ≤ p y) (hb : (∫ y,p y) ≤ B) :
    Integrable g ∧ ‖∫ y,g y‖ ≤ B := by
  have h := hp.mono' hg.aestronglyMeasurable (ae_of_all _ hd)
  exact ⟨h,(norm_integral_le_integral_norm g).trans ((integral_mono h.norm hp hd).trans hb)⟩

variable {C : ℝ} {f : ℕ → E → ℝ} {w : E → ℝ}

theorem uniform_bound (hm : ∀ j,Measurable (f j)) (hc : 0≤C) (hw : ∀ x,0≤w x)
    (h1 : Integrable w) (h2 : Integrable (fun x => w x^2))
    (hd : ∀ j x, ‖f j x‖ ≤ C*w x) (n : ℕ) (x : E) :
    Integrable (fun y => f (n+1) y * fold f n (x-y)) ∧
      ‖fold f (n+1) x‖ ≤ C^(n+2)*(∫ y,w y^2)*(∫ y,w y)^n := by
  induction n generalizing x with
  | zero =>
    let g := fun y => (w y^2+w (x-y)^2)*(C^2/2)
    refine majorized (p:=g) ((hm 1).mul ((hm 0).comp (measurable_const.sub measurable_id)))
      ((h2.add (h2.comp_sub_left x)).mul_const _) (fun y => ?_) ?_
    · rw [norm_mul]
      refine (mul_le_mul (hd 1 y) (hd 0 (x-y)) (norm_nonneg _) (mul_nonneg hc (hw _))).trans ?_
      unfold g
      nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (w y-w (x-y)))]
    · unfold g
      rw [integral_mul_const,integral_add h2 (h2.comp_sub_left x),
        integral_sub_left_eq_self (fun y => w y^2) volume x]
      norm_num
      exact le_of_eq (by ring)
  | succ n ih =>
    let b := C^(n+2)*(∫ y,w y^2)*(∫ y,w y)^n
    refine majorized (p:=fun y => w y*(C*b))
      ((hm _).mul ((fold_meas hm _).comp (measurable_const.sub measurable_id)))
      (h1.mul_const _) (fun y => ?_) ?_
    · rw [norm_mul]
      refine (mul_le_mul (hd _ y) (ih (x-y)).2 (norm_nonneg _) (mul_nonneg hc (hw _))).trans_eq ?_
      unfold b
      ring
    · rw [integral_mul_const]
      unfold b
      exact le_of_eq (by ring)

theorem root_cost {c : ℝ} (hp : 0<c) (hc : 0≤C)
    (hm : ∀ j,Measurable (f j)) (hd : ∀ j x, ‖f j x‖ ≤ C*ctEnvelope 1 c x)
    {d : ℕ} (hd' : 2≤d) (x : E) :
    Integrable (fun y => f (d-1) y * fold f (d-2) (x-y)) ∧
    ‖fold f (d-1) x‖ ≤ C^d*(∫ y,(ctEnvelope 1 c y)^2)*(∫ y,ctEnvelope 1 c y)^(d-2) := by
  obtain ⟨_,h2,h1⟩ := ct_envelope_moments hp
  simpa only [show d-2+1=d-1 by omega,Nat.sub_add_cancel hd'] using
    uniform_bound hm hc (ct_envelope_nonneg 1 c) (h1 1 (by decide)) h2 hd (d-2) x

end RootYoung
end UV.SectorPlane
