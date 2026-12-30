import UV.FermiAngleControl

/-! Ordinary derivatives of the *integrated* partition and its logarithm. -/
noncomputable section
open Real MeasureTheory Set
namespace UV.Length

def partition (h c m d θ : ℝ) := ∫ l in Ioi (0:ℝ), law h c m d θ l
def moment (h c m d : ℝ) (F : ℝ → ℝ) :=
  (∫ l in Ioi (0:ℝ), law h c m d 0 l * F l) / partition h c m d 0

theorem part_positive {h c m d : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 < m) (hd : d ≤ 1)
    (θ : ℝ) : 0 < partition h c m d θ :=
  UV.SewnScalar.positive_integral (law_int hh hc hm hd θ) (fun _ hl => law_positive _ _ _ _ _ hl)

theorem part_derivatives {h c m d : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 < m)
    (hd : d ∈ Icc (0:ℝ) 1) (θ : ℝ) :
    HasDerivAt (partition h c m d) (∫ l in Ioi (0:ℝ), first h c m d θ l) θ ∧
    HasDerivAt (deriv (partition h c m d)) (∫ l in Ioi (0:ℝ), second h c m d θ l) θ ∧
    IntegrableOn (second h c m d θ) (Ioi 0) := by
  have hi := allowance_int hh hc hm
  have f := average_derivative (F:=law h c m d) (D:=first h c m d)
    (law_int hh hc hm hd.2) hi (fun _ hl x => (law_derivatives hh hl hm c d x).1)
    (fun _ hl x => (derivative_bound hh hl hm hd c x).1)
  have g := average_derivative (F:=first h c m d) (D:=second h c m d)
    (fun x => (f x).1) hi (fun _ hl x => (law_derivatives hh hl hm c d x).2)
    (fun _ hl x => (derivative_bound hh hl hm hd c x).2) θ
  have e : deriv (partition h c m d) = fun x => ∫ l in Ioi (0:ℝ), first h c m d x l :=
    funext fun x => (f x).2.deriv
  rw [e]
  exact ⟨(f θ).2,g.2,g.1⟩

theorem inverse_fourth {h c m d : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 < m) (hd : d ≤ 1) :
    IntegrableOn (fun l => law h c m d 0 l * (l^4)⁻¹) (Ioi 0) := by
  refine (law_int_power hh hc hm hd 0 (-↑(4:ℕ))).congr ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  rw [rpow_neg (le_of_lt hl),rpow_natCast]

theorem log_hessian {h l m : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 < m) :
    deriv (deriv (logTrace h l m)) 0 = angularSecond h l m 0 := by
  have e : deriv (logTrace h l m) = angularFirst h l m :=
    funext (fun x => (log_derivatives hh hl hm x).1.deriv)
  rw [e]
  exact (log_derivatives hh hl hm 0).2.1.deriv

def weightedHessian (h c m d l : ℝ) :=
  law h c m d 0 l * (d * deriv (deriv (logTrace h l m)) 0)

theorem split_second {h l m : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 < m) (c d : ℝ) :
    second h c m d 0 l = weightedHessian h c m d l +
      (-c4 h) * (law h c m d 0 l*(l^4)⁻¹) := by
  simp only [weightedHessian,second,score,curvature,log_hessian hh hl hm,angular_zero,
    sin_zero,cos_zero]
  ring

theorem hessian_integrable {h c m d : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 < m)
    (hd : d ∈ Icc (0:ℝ) 1) : IntegrableOn (weightedHessian h c m d) (Ioi 0) := by
  refine ((part_derivatives hh hc hm hd 0).2.2.sub
    ((inverse_fourth hh hc hm hd.2).const_mul (-c4 h))).congr ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  exact sub_eq_of_eq_add (split_second hh hl hm c d)

end UV.Length
