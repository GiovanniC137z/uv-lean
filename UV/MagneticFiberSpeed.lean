import UV.MagneticFiberRows

/-!
# The projected conversion square and the low-speed bound

Use the orthogonal triplet/singlet basis for the two distinguishable spin
slots and unit-curl coordinates on the two transverse polarizations.
Enlarging the latter to the entire vector fibre preserves a lower bound.
The isometry from functions of the single Gaussian readout to normal
spectral coordinates can mix arbitrary numbers of normal particles.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real UV.SectorPlane
open scoped Topology NNReal

namespace UV.MagneticFiber
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def dispersion (m : ℝ) (k : Spatial) := Real.sqrt (m^2+‖k‖^2)
def normalEnergy (M : ℝ) (ks : List Spatial) := (ks.map (dispersion M)).sum

theorem rest_floor (m : ℝ) (k : Spatial) : m ≤ dispersion m k :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem normal_nonneg (M : ℝ) (ks : List Spatial) : 0 ≤ normalEnergy M ks := by
  induction ks with
  | nil => exact le_rfl
  | cons k ks ih =>
    simp only [normalEnergy,List.map_cons,List.sum_cons]
    exact add_nonneg (Real.sqrt_nonneg _) ih

/-- The non-vacuum normal population in the photon summand.
A mass shell for each normal quantum is retained in both channels. -/
structure State (A : Preparation μ) (F : Type*) [NormedAddCommGroup F] where
  bare : F
  photon : Lp F 2 μ
  triplet : Lp F 2 (pairLaw μ)
  singlet : Lp ℂ 2 (pairLaw μ)
  normal : X → List Spatial
  total : ∀ x, (normal x).sum = A.q x
  excited : ∀ᵐ x ∂μ, normal x = [] → photon x = 0
  unit : ‖bare‖^2 + (‖photon‖^2 + ‖triplet‖^2 + ‖singlet‖^2) = 1
  /-- Norm of the orthogonal complement of the normal vacuum in
  the *output* of the total annihilation row. -/
  other : ℝ

namespace Preparation
variable (A : Preparation μ)

def width (x : ℝ) := (A.L * (1+x^2)^(-(A.δ/3))).toNNReal
def widths := law.map A.width

theorem width_measurable : Measurable A.width := by unfold width; fun_prop

instance : IsProbabilityMeasure A.widths :=
  Measure.isProbabilityMeasure_map A.width_measurable.aemeasurable

theorem width_value (x : ℝ) : (A.width x : ℝ) = A.L * (1+x^2)^(-(A.δ/3)) := by
  have h := A.positive
  exact Real.coe_toNNReal _ (by positivity)

theorem magnetic_series (x p : ℝ) :
    HasSum (fun n => weight n (A.L*p) * mode (A.δ/3) n x)
      (exp (-(A.width x : ℝ)*p)) := by
  rw [width_value]
  convert measured_series (A.δ/3) x (A.L*p) using 2
  ring

theorem pair_series (x : ℝ) (k k' : Spatial) :
    HasSum (fun n => weight n (A.L^2*(‖k‖^2+‖k'‖^2)) * mode (2*A.δ/3) n x)
      (exp (-(A.width x : ℝ)^2 * ‖k‖^2) * exp (-(A.width x : ℝ)^2 * ‖k'‖^2)) := by
  rw [width_value,←exp_add,mul_pow,←rpow_mul_natCast (by positivity : 0 ≤ 1+x^2),
    show -(A.δ/3)*(↑(2:ℕ):ℝ) = -(2*A.δ/3) by push_cast;ring]
  convert measured_series (2*A.δ/3) x (A.L^2*(‖k‖^2+‖k'‖^2)) using 2
  ring

def residual (P : Spatial) (c : ℂ) (v : State A F) :=
  ((1/(Real.sqrt 2*A.L) : ℝ) : ℂ) • (∑' n, A.photo P v.photon n) +
    c • (∑' n, A.heat P v.triplet n)

def K (c : ℂ) := ‖((1/(Real.sqrt 2*A.L) : ℝ) : ℂ)‖ * bound (photoCap A.L) +
    ‖c‖ * bound (pairCap (A.L^2))

def complement (v : State A F) := Real.sqrt (‖v.photon‖^2+‖v.triplet‖^2+‖v.singlet‖^2)

omit [InnerProductSpace ℂ F] in
theorem complement_sq (v : State A F) :
    A.complement v ^ 2 = ‖v.photon‖^2+‖v.triplet‖^2+‖v.singlet‖^2 := Real.sq_sqrt (by positivity)

/-- c includes the (fixed) Fourier convention and the triplet
normalization. It is independent of the momentum and the coupling. -/
theorem residual_bound [SFinite μ] [CompleteSpace F] (P : Spatial) (c : ℂ) (v : State A F) :
    ‖A.residual P c v‖ ≤ A.K c * A.complement v := by
  have hl := A.positive
  have h1 := (A.photo_bound P v.photon).2
  have h2 := (A.heat_bound P v.triplet).2
  have hp : ‖v.photon‖ ≤ A.complement v := Real.le_sqrt_of_sq_le
    (by linarith [sq_nonneg ‖v.triplet‖,sq_nonneg ‖v.singlet‖])
  have ht : ‖v.triplet‖ ≤ A.complement v := Real.le_sqrt_of_sq_le
    (by linarith [sq_nonneg ‖v.photon‖,sq_nonneg ‖v.singlet‖])
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,K,add_mul,mul_assoc,mul_assoc ‖c‖]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hp
      (bound_nonneg (by unfold photoCap; positivity)))) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left ht
      (bound_nonneg (by unfold pairCap; positivity)))) (norm_nonneg _))

def photonEnergy (P : Spatial) (M : ℝ) (v : State A F) (x : X) :=
  (‖P-A.q x‖+normalEnergy M (v.normal x))*‖v.photon x‖^2

def pairEnergy (P : Spatial) (m M : ℝ) (v : State A F) (y : X × Spatial) :=
  (dispersion m y.2 + dispersion m (P-A.q y.1-y.2)+normalEnergy M (v.normal y.1))*
    (‖v.triplet y‖^2+‖v.singlet y‖^2)

def Domain (P : Spatial) (m M : ℝ) (v : State A F) :=
  Integrable (A.photonEnergy P M v) μ ∧ Integrable (A.pairEnergy P m M v) (pairLaw μ)

def free (P : Spatial) (m M : ℝ) (v : State A F) :=
  ‖P‖*‖v.bare‖^2 + ((∫ x, A.photonEnergy P M v x ∂μ) + ∫ y, A.pairEnergy P m M v y ∂pairLaw μ)

private theorem hs {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {E : Type*} [NormedAddCommGroup E]
      (w : Lp E 2 ν) : Integrable (fun x => ‖w x‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp w).1).mp (Lp.memLp w)

theorem free_gap (P : Spatial) (m M : ℝ) (v : State A F) (hv : A.Domain P m M v) :
    ‖P‖*‖v.bare‖^2 + min (2*m) M * A.complement v ^ 2 ≤ A.free P m M v := by
  have hp : M*‖v.photon‖^2 ≤ ∫ x, A.photonEnergy P M v x ∂μ := by
    rw [←integral_sq,←integral_const_mul]
    apply integral_mono_ae ((hs v.photon).const_mul M) hv.1
    filter_upwards [v.excited] with x hx
    unfold photonEnergy
    cases he : v.normal x with
    | nil => simp [hx he]
    | cons k ks =>
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simp only [normalEnergy,List.map_cons,List.sum_cons]
      exact (rest_floor M k).trans ((le_add_of_nonneg_right (normal_nonneg M ks)).trans
        (le_add_of_nonneg_left (norm_nonneg _)))
  have ht : 2*m*(‖v.triplet‖^2+‖v.singlet‖^2) ≤ ∫ y, A.pairEnergy P m M v y ∂pairLaw μ := by
    rw [←integral_sq,←integral_sq (v.singlet),←integral_add (hs v.triplet) (hs v.singlet),←integral_const_mul]
    apply integral_mono (((hs v.triplet).add (hs v.singlet)).const_mul _) hv.2
    intro y
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (by linarith [rest_floor m y.2,rest_floor m (P-A.q y.1-y.2),normal_nonneg M (v.normal y.1)])
  rw [complement_sq,free]
  apply add_le_add_left
  linarith [mul_le_mul_of_nonneg_right (min_le_right (2*m) M) (sq_nonneg ‖v.photon‖),
    mul_le_mul_of_nonneg_right (min_le_left (2*m) M) (add_nonneg (sq_nonneg ‖v.triplet‖) (sq_nonneg ‖v.singlet‖))]


def form (m M κ : ℝ) (c : ℂ) (P : Spatial) (v : State A F) :=
  A.free P m M v + κ*(‖(magneticSingularValue A.widths A.L ‖P‖ : ℂ) • v.bare +
    A.residual P c v‖^2 + v.other^2)

/-- Rayleigh values of the closed form are allowed as well. The
unobserved output and singlet slot are unrestricted. -/
def values (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (m M κ : ℝ) (c : ℂ) (P : Spatial) : Set ℝ :=
  closure {e | ∃ v : State A F, A.Domain P m M v ∧ A.form m M κ c P v = e}

def factor (d κ K p : ℝ) :=
  let s := magneticWidthLaplace A.widths p ^ 2 / (2*A.L^2)
  κ*(d-p)*s/(d-p+κ*K^2+κ*p*s)

private theorem eliminate {p d b κ K t s e r : ℝ} (hp : 0 < p) (hd : p < d)
    (hk : 0 < κ) (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : t^2+s^2=1)
    (h : (d-p)*s^2+κ*r^2 ≤ e-p)
    (hb : 0 ≤ b) (hh : b*t - K*s ≤ r) :
    κ*(d-p)*(b^2/p)/(d-p+κ*K^2+κ*p*(b^2/p)) ≤ e/p-1 := by
  have ha := sub_pos.mpr hd
  have h1 := magnetic_minimize_row (K:=K) (s:=s) ha hk (mul_nonneg hb ht)
  have h2 := pow_le_pow_left₀ (le_max_right _ 0) (max_le hh hr) 2
  have h3 : κ*(d-p)/(d-p+κ*K^2)*(b*t)^2 ≤ e-p := h1.trans (by nlinarith [mul_le_mul_of_nonneg_left h2 hk.le])
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h3
  have h4 : (d-p)*s^2 ≤ e-p := by linarith [mul_nonneg hk.le (sq_nonneg r)]
  rw [show e/p-1=(e-p)/p by field_simp, mul_assoc κ p, mul_div_cancel₀ _ hp.ne',
    div_le_div_iff₀ (by positivity) hp]
  field_simp
  nlinarith only [h3,mul_le_mul_of_nonneg_left h4 (show 0 ≤ κ*b^2 by positivity),
    congrArg (κ*(d-p)*b^2*·) hu]

theorem speed_rayleigh [SFinite μ] [CompleteSpace F] {m M κ : ℝ} (hk : 0 < κ)
    (c : ℂ) (P : Spatial) (hp : 0 < ‖P‖) (hd : ‖P‖ < min (2*m) M) {e : ℝ}
    (he : e ∈ A.values F m M κ c P) :
    A.factor (min (2*m) M) κ (A.K c) ‖P‖ ≤ e/‖P‖-1 := by
  suffices A.values F m M κ c P ⊆ {x | A.factor (min (2*m) M) κ (A.K c) ‖P‖ ≤ x/‖P‖-1} from this he
  apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
  rintro _ ⟨v,hv,rfl⟩
  let b := magneticSingularValue A.widths A.L ‖P‖
  let z := (b:ℂ) • v.bare + A.residual P c v
  have hb : 0 ≤ b := by
    have hl := A.positive
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => (exp_pos _).le)
  have hu : ‖v.bare‖^2 + A.complement v ^ 2 = 1 := by rw [complement_sq,v.unit]
  have hh : b*‖v.bare‖ - A.K c*A.complement v ≤ ‖z‖ := by
    have h := norm_sub_le z (A.residual P c v)
    rw [show z-A.residual P c v = (b:ℂ) • v.bare by simp [z],norm_smul,Complex.norm_real,
      Real.norm_of_nonneg hb] at h
    linarith [A.residual_bound P c v]
  change A.factor _ _ _ _ ≤ A.form _ _ _ _ _ _ / ‖P‖ - 1
  simp only [factor,←magnetic_singular_square A.widths A.L ‖P‖ hp]
  apply eliminate hp hd hk (norm_nonneg _) (norm_nonneg z) hu _ hb hh
  change _ ≤ A.free P m M v + κ*(‖z‖^2+v.other^2) - ‖P‖
  linarith [A.free_gap P m M v hv,congrArg (‖P‖*·) hu,mul_nonneg hk.le (sq_nonneg v.other)]

/-- The same finite K works for both branches and all couplings.
An extended-real liminf avoids any upper-growth hypothesis. -/
theorem magnetic_speed [SFinite μ] [CompleteSpace F] {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (c : ℂ) : ∃ K : ℝ, ∀ κ : ℝ, 0 < κ → ∀ E : Spatial → ℝ,
      (∀ᶠ P in magneticSoftMomenta, E P ∈ A.values F m M κ c P) →
      let d := min (2*m) M
      0 < κ*d/(2*A.L^2*(d+κ*K^2)) ∧
       (↑(κ*d/(2*A.L^2*(d+κ*K^2)) : ℝ) : EReal) ≤
        liminf (fun P => (↑(E P/‖P‖-1) : EReal)) magneticSoftMomenta := by
  refine ⟨A.K c,?_⟩
  intro κ hk E hE d
  have hd : 0 < d := lt_min (by positivity) hM
  have hl := A.positive
  have hpos : ∀ᶠ P in magneticSoftMomenta, 0 < ‖P‖ := magnetic_spatial_norm_soft.eventually self_mem_nhdsWithin
  have hp := (tendsto_nhdsWithin_iff.mp magnetic_spatial_norm_soft).1
  have hpd : ∀ᶠ P in magneticSoftMomenta, ‖P‖ < d := hp.eventually (gt_mem_nhds hd)
  have hW := (((magnetic_width_soft_limit A.widths).comp magnetic_spatial_norm_soft).pow 2).div_const (2*A.L^2)
  have hlim : Tendsto (fun P => A.factor d κ (A.K c) ‖P‖) magneticSoftMomenta
      (𝓝 (κ*d/(2*A.L^2*(d+κ*A.K c^2)))) := by
    have h := (((hp.const_sub d).const_mul κ).mul hW).div
      (((hp.const_sub d).add_const (κ*A.K c^2)).add ((hp.const_mul κ).mul hW)) (by
        simp only [mul_zero,zero_mul,add_zero,sub_zero]; positivity)
    simp only [mul_zero,zero_mul,add_zero,sub_zero,one_pow] at h
    convert h using 2
    field_simp
  refine ⟨by positivity, (EReal.tendsto_coe.mpr hlim).liminf_eq.ge.trans ?_⟩
  refine liminf_le_liminf ?_
  filter_upwards [hpos,hpd,hE] with P hp' hd' he using
    EReal.coe_le_coe_iff.mpr (A.speed_rayleigh hk c P hp' hd' he)

end Preparation
end UV.MagneticFiber
