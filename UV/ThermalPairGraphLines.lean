import UV.ThermalPairUniformBox
import UV.ContinueTwoBandSpectralMarkedBounds
import UV.ContinueWilsonGraphHopSum
import Mathlib.Analysis.PSeries

/-! Positive envelopes of the bare pair-model lines on the full thermal
and spatial lattices. Charged modes use half-integer frequencies. The
spatially constant Maxwell mode has zero magnetic numerator. -/
noncomputable section
namespace UV.ThermalPair.Graph
open Real UV.SectorPlane

abbrev Transfer := ℤ × OrderedHopWinding

def radius (d : ℝ) (p : OrderedHopWinding) := ‖orderedTorusMomentum (fun _ => d) p‖

def magneticLine (t d r : ℝ) (q : Transfer) : ℝ :=
  let k := radius d q.2
  k^2*exp (-(2*r)*k)/((t*(q.1:ℝ))^2+k^2)

theorem magnetic_nonneg (t d r : ℝ) (q : Transfer) : 0 ≤ magneticLine t d r q := by
  unfold magneticLine; positivity

theorem magnetic_le_one {r : ℝ} (hr : 0≤r) (t d : ℝ) (q : Transfer) : magneticLine t d r q ≤ 1 := by
  let k := radius d q.2
  have hk : 0≤k := norm_nonneg _
  have he : exp (-(2*r)*k)≤1 := exp_le_one_iff.mpr (by nlinarith)
  by_cases h : (t*(q.1:ℝ))^2+k^2=0
  · simp [magneticLine,k] at h ⊢
    simp [h]
  · change k^2*exp _ / _ ≤ 1
    apply (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr
    calc _ ≤ k^2 := mul_le_of_le_one_right (sq_nonneg _) he
         _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)

/-- Spatial Gaussian retained after discarding all but one double-ended
heat factor in a closed charged cycle. -/
def heat (d u : ℝ) (p : OrderedHopWinding) := exp (-u*(radius d p)^2)

theorem heat_summable {d u : ℝ} (hd : 0<d) (hu : 0<u) : Summable (heat d u) := by
  obtain ⟨C,hC,hh⟩ := ordered_torus_gaussian_shift (δ := fun _ => d) (fun _ => hd) hu
  simpa only [heat,radius,add_zero,mul_one,one_pow] using (hh 1 zero_lt_one le_rfl 0).1

/-- Spatially exponential magnetic weight on the full reciprocal lattice. -/
private theorem spatial_exp {d r : ℝ} (hd : 0<d) (hr : 0<r) :
    Summable (fun p => exp (-r*radius d p)) := by
  let c := r*d/3
  have hc : 0<c := by dsimp [c]; positivity
  have nz : Summable (fun n : ℕ => exp (-c*(n:ℝ))) := by
    simpa [neg_mul,mul_comm] using Real.summable_pow_mul_exp_neg_nat_mul 0 hc
  have iz : Summable (fun n : ℤ => exp (-c*|(n:ℝ)|)) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have pos (n : ℕ) : |(n:ℝ)|=(n:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    constructor <;> simpa [pos] using nz
  apply (UV.wilson_summable_product (V := Fin 3) (fun _ (n:ℤ) => (exp_pos (-c*|(n:ℝ)|)).le)
    (fun _ => iz)).of_nonneg_of_le (fun _ => (exp_pos _).le)
  intro p
  change _ ≤ ∏ j, exp (-c*|(p j:ℝ)|)
  rw [←exp_sum,exp_le_exp,Fin.sum_univ_three]
  have axis (j : Fin 3) : d*|(p j:ℝ)|≤radius d p := by
    have h := PiLp.norm_apply_le (orderedTorusMomentum (fun _ => d) p) j
    change |d*(p j:ℝ)|≤_ at h
    simpa only [abs_mul,abs_of_pos hd] using h
  dsimp only [c]
  nlinarith only [mul_le_mul_of_nonneg_left (axis 0) hr.le,
    mul_le_mul_of_nonneg_left (axis 1) hr.le,mul_le_mul_of_nonneg_left (axis 2) hr.le]

private theorem spatial_poly {d r : ℝ} (hd : 0<d) (hr : 0<r) :
    Summable (fun p => (radius d p)^2*exp (-(2*r)*radius d p)) := by
  apply ((spatial_exp hd hr).mul_left (2/r^2)).of_nonneg_of_le (fun _ => by positivity)
  intro p
  let k := radius d p
  have hk : 0≤k := norm_nonneg _
  have pol := Real.pow_div_factorial_le_exp (r*k) (mul_nonneg hr.le hk) 2
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat] at pol
  have cap : k^2 ≤ 2/r^2 * exp (r*k) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hr)]
    nlinarith only [pol]
  calc _ ≤ (2/r^2*exp (r*k))*exp (-(2*r)*k) :=
          mul_le_mul_of_nonneg_right cap (exp_pos _).le
       _ = _ := by rw [mul_assoc,←exp_add,show r*k+ -(2*r)*k= -r*k by ring]

/-- The full Matsubara and spatial magnetic line is summable jointly at
fixed positive frequency and momentum spacings, and positive depth. -/
theorem magnetic_summable {t d r : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r) :
    Summable (magneticLine t d r) := by
  let z := fun n : ℤ => if n=0 then (1:ℝ) else 0
  let j := fun n : ℤ => t⁻¹^2*(1/(n:ℝ)^2)
  have hz : Summable z := summable_of_ne_finset_zero (s := {0}) (by simp [z])
  have hj : Summable j := (Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left _
  have prod {f : ℤ→ℝ} {g : OrderedHopWinding→ℝ} (hf : Summable f) (hg : Summable g)
      (pf : ∀ i, 0≤f i) (pg : ∀ i, 0≤g i) : Summable (fun q : Transfer => f q.1*g q.2) := by
    exact hf.mul_of_nonneg hg pf pg
  have H0 := prod hz (spatial_exp hd (mul_pos (by norm_num : 0<(2:ℝ)) hr))
    (fun i => by dsimp [z]; split <;> simp) (fun _ => (exp_pos _).le)
  have H1 := prod hj (spatial_poly hd hr) (fun i => by dsimp [j]; positivity) (fun _ => by positivity)
  apply (H0.add H1).of_nonneg_of_le (magnetic_nonneg t d r)
  rintro ⟨n,p⟩
  let k := radius d p
  have hk : 0≤k := norm_nonneg _
  by_cases hn : n=0
  · subst n
    by_cases h : k=0
    · simp [magneticLine,z,j,k] at h ⊢
      simp [h]
    · have h' : radius d p ≠ 0 := h
      simp [magneticLine,z,j,h',mul_comm]
  · have hn' : (n:ℝ)≠0 := by exact_mod_cast hn
    change k^2*exp _ / ((t*(n:ℝ))^2+k^2) ≤ z n*_+j n*(k^2*exp _)
    rw [show z n=0 from if_neg hn,zero_mul,zero_add]
    calc _ ≤ k^2*exp (-(2*r)*k)/(t*(n:ℝ))^2 := by
            apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero (mul_ne_zero ht.ne' hn')) (le_add_of_nonneg_right (sq_nonneg _))
         _ = _ := by dsimp only [j,k]; field_simp

/-- Half-integer fermionic frequency on a thermal circle with spacing t. -/
def fermionFrequency (t : ℝ) (n : ℤ) := t*((n:ℝ)+1/2)

def freqBound (m t : ℝ) (n : ℤ) := twoBandFrequencyBound m (fermionFrequency t n)

theorem freq_nonneg (m t : ℝ) (n : ℤ) : 0≤freqBound m t n := by
  unfold freqBound twoBandFrequencyBound; positivity

/-- Square summability before translating or reversing a loop routing. -/
theorem frequency_square_summable {m t : ℝ} (ht : 0<t) :
    Summable (fun n : ℤ => (freqBound m t n)^2) := by
  have H := (Real.summable_one_div_int_add_rpow (1/2) 2).mpr (by norm_num)
  have sm : Summable (fun n : ℤ => t⁻¹^2*(1/((n:ℝ)+1/2)^2)) := by
    simpa only [Real.rpow_two,sq_abs] using H.mul_left (t⁻¹^2)
  apply sm.of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  have hx : (n:ℝ)+1/2≠0 := by
    have h : (2*(n:ℝ)+1)≠0 := by exact_mod_cast (show 2*n+1≠0 by omega)
    intro e
    apply h
    linarith
  rw [freqBound,twoBand_frequency_bound_sq]
  change ((t*((n:ℝ)+1/2))^2+m^2)⁻¹ ≤ _
  calc _ ≤ ((t*((n:ℝ)+1/2))^2)⁻¹ :=
            inv_anti₀ (sq_pos_of_ne_zero (mul_ne_zero ht.ne' hx)) (le_add_of_nonneg_right (sq_nonneg _))
       _ = _ := by simp [mul_pow,inv_pow,mul_comm]

/-- The charged line in a fixed spin/species contraction, with both
independent endpoint heat multipliers and the actual massive energy.
The time variable belongs to the imaginary-time carrier. -/
def chargedLine (t d u m : ℝ) (q : Transfer) : ℂ :=
  (heat d u q.2:ℂ)*hoppingInterval (sqrt (m^2+(radius d q.2)^2)) (fermionFrequency t q.1)

theorem charged_bound {m u : ℝ} (hm : 0<m) (hu : 0≤u) (t d : ℝ) (q : Transfer) :
    ‖chargedLine t d u m q‖ ≤ heat d u q.2*freqBound m t q.1 ∧
      heat d u q.2 ≤ 1 ∧ freqBound m t q.1 ≤ m⁻¹ := by
  let p := radius d q.2
  let E := sqrt (m^2+p^2)
  have e : 0≤E := sqrt_nonneg _
  have mass : m^2 ≤ E^2 := by
    rw [show E^2=m^2+p^2 from sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨?_,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sq_nonneg _)),
    (twoBand_resolvent_bound hm 0 _).2⟩
  rw [chargedLine,norm_mul,hopping_interval_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤heat d u q.2 from (exp_pos _).le),abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply inv_anti₀ (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hm)))
  exact sqrt_le_sqrt (add_le_add_left mass _)

end UV.ThermalPair.Graph
