import UV.SwitchedFinishDebt
/-! Polynomial spatial envelope retaining Gaussian summability in
the unfolded displacement and in the net winding simultaneously. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff


open private propagator_prefactor from UV.ClosedFinishUpper
open private spatial_integrable from UV.ClosedFinishFinite

def liftEnergy (y w:Spatial) (u:ℝ) := 1+‖y‖^2+‖w‖^2/u

theorem lift_energy_bounds {r u:ℝ} (hr:r∈Ioc (0:ℝ) 1) (hu:u∈Ioc (0:ℝ) 1)
    (y w:Spatial) :
    let z:=sqrt r • y
    let F:=liftEnergy y w u
    1≤F ∧ (‖z‖+‖w‖)^2≤2*F ∧ ‖z+w‖^2≤2*F ∧ ‖z‖+‖w‖≤2*F ∧ ‖z‖^2≤F := by
  intro z F
  have hz : ‖z‖^2=r*‖y‖^2 := by unfold z;rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hr.1.le]
  have zi : ‖z‖^2 ≤ ‖y‖^2 := hz.trans_le (mul_le_of_le_one_left (sq_nonneg _) hr.2)
  have wi : ‖w‖^2 ≤ ‖w‖^2/u := by
    rw [le_div_iff₀ hu.1]
    exact mul_le_of_le_one_right (sq_nonneg _) hu.2
  have a : 1+‖z‖^2+‖w‖^2≤F := add_le_add (add_le_add le_rfl zi) wi
  have b : (‖z‖+‖w‖)^2 ≤ 2*F := by nlinarith only [a,sq_nonneg (‖z‖-‖w‖)]
  exact ⟨by nlinarith,b,(pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans b,
    by nlinarith [sq_nonneg (‖z‖+‖w‖-1)],by nlinarith⟩

theorem wind_energy {b r u L:ℝ} (hb:0<b) (hr:0<r) (hu:0<u) (hl:0<L)
    (rm:r≤2*b) (um:u≤2*b) (y w:Spatial) (period:L≤‖sqrt r • y+w‖) :
    b⁻¹ ≤ 4/L^2 * liftEnergy y w u := by
  let z := sqrt r • y
  have hz : ‖z‖^2=r*‖y‖^2 := by unfold z;rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hr.le]
  have zi : ‖z‖^2 ≤ 2*b*‖y‖^2 := hz.trans_le (mul_le_mul_of_nonneg_right rm (sq_nonneg _))
  have wi : ‖w‖^2 ≤ 2*b*(‖w‖^2/u) := by
    rw [←mul_div_assoc,le_div_iff₀ hu,mul_comm]
    exact mul_le_mul_of_nonneg_right um (sq_nonneg _)
  have gap := pow_le_pow_left₀ hl.le (period.trans (norm_add_le z w)) 2
  unfold liftEnergy
  rw [inv_le_iff_one_le_mul₀ hb,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [gap,sq_nonneg (‖z‖-‖w‖),zi,wi,hb]

variable {T d κ m:ℝ}

def chartEnergy (d:ℝ) (q:ReturnHistory T) :=
  liftEnergy q.2.2.2 (lastLift d q) (lastR q)

set_option maxHeartbeats 1100000 in
theorem heat_envelope (hd:0<d) (hk:0<κ) (hm:0<m) (N:ℕ) :
    ∃ G:ReturnMarks→ℝ, Integrable G (Measure.count.prod ((returnCellLaw d).prod volume)) ∧
    ∀ q:ReturnHistory T,q.1.1∈returnTimes T → firstR q∈Ioc (0:ℝ) 1 → lastR q∈Ioc (0:ℝ) 1 →
    0≤G q.2 ∧ returnWeight κ m d q * chartEnergy d q ^ N ≤ G q.2*(lastR q)⁻¹^2 := by
  let c := (32*κ)⁻¹
  let K := ((4*π*κ)^(3/2:ℝ))⁻¹
  let D := ((N.factorial:ℝ)/c^N*exp c)
  let G (q:ReturnMarks) := K^2*D*(orderedHopWindingGaussian c (2*π/d) 0 q.1 * exp (-(‖q.2.2‖^2/(8*κ))))
  have hc : 0<c := by unfold c;positivity
  have hk0 : 0≤K := by unfold K;positivity
  have d0 : 0≤D := by unfold D;positivity
  refine ⟨G,(spatial_integrable hd hk).const_mul (K^2*D),?_⟩
  intro q slab hr hu
  refine ⟨by unfold G orderedHopWindingGaussian; positivity,?_⟩
  let r := firstR q
  let u := lastR q
  let y := q.2.2.2
  let z := firstLift q
  let w := lastLift d q
  let v := orderedHopLattice (2*π/d) q.2.1
  let F := chartEnergy d q
  have vu : z+w=v := add_sub_cancel ..
  have pu : 0<u := hu.1
  obtain ⟨one,_,gap,_,_⟩ := lift_energy_bounds hr hu y w
  have pf : 0≤F := zero_le_one.trans one
  change ‖z+w‖^2≤2*F at gap
  rw [vu] at gap
  have ep : exp (-((4*κ)⁻¹*‖y‖^2))*exp (-((4*(κ*u))⁻¹*‖w‖^2)) ≤
      exp (-(c*F))*exp c*exp (-c*‖v‖^2)*exp (-(‖y‖^2/(8*κ))) := by
    simp only [←exp_add,exp_le_exp]
    have bd : ‖v‖^2 ≤ 2*(1+‖y‖^2+‖w‖^2/u)-2 := by
      have hz : ‖z‖^2=r*‖y‖^2 := by
        change ‖sqrt r • y‖^2=_;rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hr.1.le]
      have zi : ‖z‖^2 ≤ ‖y‖^2 := hz.trans_le (mul_le_of_le_one_left (sq_nonneg _) hr.2)
      have wi : ‖w‖^2 ≤ ‖w‖^2/u := by
        rw [le_div_iff₀ hu.1]
        exact mul_le_of_le_one_right (sq_nonneg _) hu.2
      have ab := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
      rw [vu] at ab
      nlinarith only [ab,zi,wi,sq_nonneg (‖z‖-‖w‖)]
    change _ ≤ -(c*(1+‖y‖^2+‖w‖^2/u)) + c + -c*‖v‖^2 + _
    unfold c
    field_simp at bd ⊢
    nlinarith only [bd,mul_nonneg pu.le (sq_nonneg ‖y‖),sq_nonneg ‖w‖]
  have expb : F^N*(exp (-((4*κ)⁻¹*‖y‖^2))*exp (-((4*(κ*u))⁻¹*‖w‖^2))) ≤
      D*(exp (-c*‖v‖^2)*exp (-(‖y‖^2/(8*κ)))) := by
    apply (mul_le_mul_of_nonneg_left ep (pow_nonneg pf N)).trans
    exact (show F^N*_ = (F^N*exp (-(c*F))) * (exp c*exp (-c*‖v‖^2)*exp (-(‖y‖^2/(8*κ)))) by ring).trans_le
      ((mul_le_mul_of_nonneg_right (UV.pow_mul_exp_neg_le hc pf N) (by positivity)).trans_eq (by unfold D;ring))
  have mass : exp (-(2*m*(q.1.1.2-q.1.1.1))) ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr slab.2.1.le)))
  have bd : returnWeight κ m d q ≤ twoBandDisplacementDensity (sqrt κ) y *
      twoBandDisplacementDensity (sqrt (κ*u)) w :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by unfold twoBandDisplacementDensity;positivity)
      mass) (by unfold twoBandDisplacementDensity;positivity)
  refine (mul_le_mul_of_nonneg_right bd (pow_nonneg pf N)).trans ?_
  unfold twoBandDisplacementDensity
  rw [sq_sqrt hk.le,sq_sqrt (mul_pos hk pu).le]
  change _ ≤ K^2*D*(exp (-c*‖v-0‖^2)*exp (-(‖y‖^2/(8*κ))))*u⁻¹^2
  rw [sub_zero]
  have pre := mul_le_mul_of_nonneg_left (propagator_prefactor hk hu) hk0
  have fin := mul_le_mul pre expb (by positivity) (by positivity)
  unfold K u at *
  linarith only [fin]

end UV.ClosedReturn
