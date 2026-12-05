import UV.PhotonRadialRings
import UV.RadialEndpointExpansion

/-! In the logarithmic-depth model a single exponential depth is shared
by all insertions, including all powers of its covariance coefficient. -/
noncomputable section
open Filter Set MeasureTheory Real
namespace UV.PhotonRings

def depthLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun r : ℝ => ENNReal.ofReal (exp (-r)))

private theorem expectation (f : ℝ→ℝ) :
    (∫ r,f r ∂depthLaw)=∫ r in Ioi (0:ℝ),exp (-r)*f r := by
  unfold depthLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

theorem depth_probability : IsProbabilityMeasure depthLaw := by
  constructor
  rw [depthLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hi := UV.radial_exponential_nat_moment_integrable (a:=1) zero_lt_one 0
  simp at hi
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun r => (exp_pos (-r)).le),integral_exp_neg_Ioi_zero,ENNReal.ofReal_one]

/-- Transport the uniform squared projection on the A4 shell, U, to its
logarithmic depth. The endpoint U=1 carries zero Lebesgue mass. -/
theorem uniform_to_log_depth :
    Measure.map (fun U : ℝ => -log U) (volume.restrict (Ioc (0:ℝ) 1))=depthLaw := by
  letI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  apply Measure.ext_of_Ici
  intro a
  have meas : Measurable (fun U : ℝ => -log U) := Real.measurable_log.neg
  rw [Measure.map_apply meas measurableSet_Ici,Measure.restrict_apply (meas measurableSet_Ici)]
  have pre : (fun U : ℝ => -log U) ⁻¹' Ici a ∩ Ioc 0 1 = Ioc 0 (min 1 (exp (-a))) := by
    ext x
    constructor
    · rintro ⟨h,lo,hi⟩
      exact ⟨lo,le_min hi ((log_le_iff_le_exp lo).mp (by change a≤ -log x at h; linarith))⟩
    · rintro ⟨lo,hi⟩
      have H := (log_le_iff_le_exp lo).mpr (hi.trans (min_le_right ..))
      exact ⟨by change a≤ -log x; linarith,lo,hi.trans (min_le_left ..)⟩
  rw [pre,volume_Ioc,sub_zero,depthLaw,withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  by_cases ha : a≤0
  · have sets : Ici a ∩ Ioi (0:ℝ)=Ioi 0 := inter_eq_right.mpr (fun r hr => ha.trans hr.le)
    rw [sets,min_eq_left (one_le_exp_iff.mpr (neg_nonneg.mpr ha)),
      ←ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0) (ae_of_all _ fun r => (exp_pos (-r)).le),
      integral_exp_neg_Ioi_zero]
  · have ap := lt_of_not_ge ha
    have sets : Ici a ∩ Ioi (0:ℝ)=Ici a := inter_eq_left.mpr (fun r hr => ap.trans_le hr)
    rw [sets,min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr ap.le)),
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      ←ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a) (ae_of_all _ fun r => (exp_pos (-r)).le),
      integral_exp_neg_Ioi]

def depthRing (p : ℕ) (u : ℝ) := ∫ r, (r^2/2*exp (-(r*u)))^p ∂depthLaw
def ringValue (p : ℕ) (u : ℝ) := ((2*p).factorial:ℝ)/(2^p*(1+p*u)^(2*p+1))

/-- Exact expectation with one shared record, including order zero. -/
theorem log_depth_ring (p : ℕ) {u : ℝ} (hu : 0≤u) :
    depthRing p u=ringValue p u := by
  have rate : 0<1+(p:ℝ)*u := by positivity
  have eq (r : ℝ) : exp (-r)*(r^2/2*exp (-(r*u)))^p =
      (r^(2*p)*exp (-((1+p*u)*r)))/2^p := by
    rw [mul_pow,div_pow,←pow_mul,←exp_nat_mul]
    rw [show -((1+(p:ℝ)*u)*r)= -r+(p:ℝ)*(-(r*u)) by ring,exp_add]; ring
  rw [depthRing,expectation]
  simp_rw [eq]
  rw [integral_div,UV.radial_exponential_nat_moment rate (2*p)]
  unfold ringValue; rw [div_div,mul_comm ((1+(p:ℝ)*u)^(2*p+1))]

/-- The four-dimensional radial integral is absolutely finite at all
positive orders for the physical argument u=L²X. -/
theorem all_log_depth_rings {L : ℝ} (hL : 0<L) (p : ℕ) (hp : 0<p) :
    IntegrableOn (fun X : ℝ => X*|depthRing p (L^2*X)|) (Ioi 0) := by
  let t := (p:ℝ)*L^2
  let C := ((2*p).factorial:ℝ)/(2:ℝ)^p
  have tp : 0<t := mul_pos (Nat.cast_pos.mpr hp) (sq_pos_of_pos hL)
  have cp : 0≤C := by dsimp [C]; positivity
  let f := fun X : ℝ => C/(1+t*X)^(2*p+1)
  have val {X : ℝ} (hx : 0<X) : depthRing p (L^2*X)=f X := by
    rw [log_depth_ring p (mul_nonneg (sq_nonneg _) hx.le)]
    dsimp only [ringValue,f,C,t]; rw [mul_assoc (p:ℝ),div_div]
  have bounds {X : ℝ} (hx : 0<X) : |f X|≤C ∧ |f X|≤(C/t^3)/X^3 := by
    have tx := mul_pos tp hx
    have base : 1≤1+t*X := by linarith
    have hn : 3≤2*p+1 := by omega
    have den := one_le_pow₀ base (n:=2*p+1)
    dsimp only [f]; rw [abs_of_nonneg (div_nonneg cp (zero_le_one.trans den))]
    refine ⟨div_le_self cp den,?_⟩
    have inc := (pow_le_pow_left₀ tx.le (le_add_of_nonneg_left zero_le_one) 3).trans (pow_le_pow_right₀ base hn)
    calc _ ≤ C/(t*X)^3 := div_le_div_of_nonneg_left cp (pow_pos tx 3) inc
         _ = _ := by rw [mul_pow]; ring
  have H := integrable_rings (f:=f) (by dsimp [f]; fun_prop) (fun X h => (bounds h.1).1)
    (fun X h => (bounds (zero_lt_one.trans h)).2) 1 zero_lt_one
  apply H.congr_fun _ measurableSet_Ioi
  intro X hx
  simp only [pow_one,val hx]

end UV.PhotonRings
