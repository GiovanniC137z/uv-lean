import UV.ConformalRadialComparison

/-! Comparison in physical radius using the divergence-form flux P u'. -/
noncomputable section
open Real Set
namespace UV.OpticalCollar
variable {b k : ℝ} {P Q h v : ℝ → ℝ}

def dominates (P Q : ℝ → ℝ) (b k : ℝ) (u w : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 b) ∧ ∀ r ∈ Ioo 0 b,
    HasDerivAt u ((P r)⁻¹*w r) r ∧
      ∃ z, HasDerivAt w z r ∧ z ≤ Q r*k^2*u r

theorem compare {g w : ℝ → ℝ}
    (hb : 0<b) (hp : ∀ r∈Ioo 0 b, 0<P r) (hq : ∀ r∈Ioo 0 b, 0<Q r)
    (hk : 0<k) (hh : dominates P Q b k h v)
    (hg : dominates P Q b k (fun x => -g x) (fun x => -w x))
    (ha : g 0 ≤ h 0) (hz : g b ≤ h b) :
    ∀ r∈Icc 0 b, g r ≤ h r := by
  have H := FreeSlopeTip.flux_interval hb (fun x => (P x)⁻¹)
    (fun x => h x + -g x) (fun x => v x + -w x) (fun r hr => inv_pos.mpr (hp r hr))
    (hh.1.add hg.1) (by linarith) (by linarith)
    (fun x hx => by rw [mul_add]; exact (hh.2 x hx).1.add (hg.2 x hx).1)
    (by
      intro x hx hn
      obtain ⟨u,hu,he⟩ := (hh.2 x hx).2
      obtain ⟨a,ha,hf⟩ := (hg.2 x hx).2
      refine ⟨_,?_,hu.add ha⟩
      have hn' := mul_neg_of_pos_of_neg (mul_pos (hq x hx) (sq_pos_of_pos hk)) hn
      linarith)
  intro r hr
  linarith [H r hr]

theorem exp_slope (a c : ℝ) (x : ℝ) :
    HasDerivAt (fun r => exp (a*r+c)) (a*exp (a*x+c)) x := by
  simpa [mul_comm] using ((((hasDerivAt_id' x).const_mul a).add_const c).exp)

theorem exp_flux (a c : ℝ) {x d : ℝ} (hp : HasDerivAt P d x) :
    HasDerivAt (fun r => P r*(a*exp (a*r+c))) ((d*a+P x*a^2)*exp (a*x+c)) x := by
  convert hp.mul ((exp_slope a c x).const_mul a) using 1
  ring

end UV.OpticalCollar
