import UV.ExchangeDepthCrossLoop
import UV.ExchangeDirectMass

/-! Reserve half of each heat exponent before summing all winding sectors. The remaining Gaussian controls every finite length mark. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.density_formula from UV.ExchangeDirectMass
open private UV.ClosedReturn.density_cap from UV.SwitchedReturnHeat

def heat (κ u : ℝ) (z : Spatial) := twoBandDisplacementDensity (sqrt (κ*u)) z
def broaden : ℝ := (2:ℝ)^(3/2:ℝ)
def rate (κ : ℝ) := (64*κ)⁻¹
def length4 (z : Fin 4→Spatial) := ∑ i, ‖z i‖
def energy4 (z : Fin 4→Spatial) := ∑ i, ‖z i‖^2

theorem heat_nn (κ u : ℝ) (z : Spatial) : 0≤heat κ u z := by unfold heat twoBandDisplacementDensity; positivity
theorem broaden_pos : 0<broaden := by unfold broaden; positivity
theorem rate_pos (hk : 0<κ) : 0<rate κ := by unfold rate; positivity

theorem heat_broaden (hk : 0<κ) {u : ℝ} (hu : u∈Ioc (0:ℝ) 1) (z : Spatial) :
    exp ((8*κ)⁻¹*‖z‖^2)*heat κ u z ≤ broaden * heat (2*κ) u z := by
  have p := hu.1
  let A := ((4*π*(κ*u))^(3/2:ℝ))⁻¹
  have hA : 0≤A := by unfold A; positivity
  have e : broaden * heat (2*κ) u z = A*exp (-(‖z‖^2/(8*κ*u))) := by
    unfold broaden heat A
    rw [UV.ClosedReturn.density_formula (by positivity),show 4*π*(2*κ*u)=2*(4*π*(κ*u)) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),mul_inv_rev,
      show 4*(2*κ)*u=8*κ*u by ring]
    field_simp
  rw [e,heat,UV.ClosedReturn.density_formula (by positivity),mul_left_comm,←exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA
  have b := mul_le_of_le_one_right (sq_nonneg ‖z‖) hu.2
  field_simp
  linarith

theorem four_broaden (hk : 0<κ) (u : Fin 4→ℝ) (hu : ∀ i,u i∈Ioc (0:ℝ) 1) (z : Fin 4→Spatial) :
    exp ((8*κ)⁻¹*energy4 z)*(∏ i,heat κ (u i) (z i)) ≤
      broaden^4*(∏ i,heat (2*κ) (u i) (z i)) := by
  have b := Finset.prod_le_prod (s:=Finset.univ)
    (fun i _ => mul_nonneg (exp_nonneg _) (heat_nn κ (u i) (z i)))
    (fun i _ => heat_broaden hk (hu i) (z i))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    energy4,Finset.mul_sum,Real.exp_sum] using b

theorem sum_geom (z : Fin 4→Spatial) :
    length4 z+‖∑ i,z i‖^2≤2+8*energy4 z := by
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.univ : Finset (Fin 4)) z) 2
  unfold length4 energy4
  simp only [Fin.sum_univ_four] at *
  let x := ‖z 0‖
  let y := ‖z 1‖
  let w := ‖z 2‖
  let v := ‖z 3‖
  nlinarith only [a,sq_nonneg (x-y),sq_nonneg (w-v),sq_nonneg (x+y-(w+v)),
    sq_nonneg (x-1/2),sq_nonneg (y-1/2),sq_nonneg (w-1/2),sq_nonneg (v-1/2),
    sq_nonneg x,sq_nonneg y,sq_nonneg w,sq_nonneg v]

def reserve (κ : ℝ) (j : ℕ) :=
  ((j.factorial:ℝ)/(rate κ)^j)*exp (2*rate κ)*broaden^4

theorem reserve_pos (hk : 0<κ) (j : ℕ) : 0<reserve κ j := by
  have := rate_pos hk
  have := broaden_pos
  unfold reserve
  positivity

theorem wind_reserve (hk : 0<κ) (j : ℕ) (u : Fin 4→ℝ) (hu : ∀ i,u i∈Ioc (0:ℝ) 1) (z : Fin 4→Spatial) :
    length4 z ^ j * (∏ i,heat κ (u i) (z i)) ≤
      reserve κ j * exp (-rate κ * ‖∑ i,z i‖^2) * (∏ i,heat (2*κ) (u i) (z i)) := by
  have pc := rate_pos hk
  let c := rate κ
  let A := (j.factorial:ℝ)/c^j
  let Q := energy4 z
  let F := ∏ i,heat κ (u i) (z i)
  let H := ∏ i,heat (2*κ) (u i) (z i)
  let W := exp (-c * ‖∑ i,z i‖^2)
  have pA : 0≤A := by dsimp [A,c]; positivity
  have pF : 0≤F := Finset.prod_nonneg fun _ _ => heat_nn ..
  have pW : 0≤W := exp_nonneg _
  have pL : 0≤length4 z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have b : length4 z^j * exp (-(c*length4 z)) ≤ A := UV.pow_mul_exp_neg_le pc pL j
  have e : length4 z^j ≤ A * exp (c*length4 z) := by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at b
    exact b
  have g : exp (c*length4 z) ≤ exp (2*c) * W * exp ((8*κ)⁻¹*Q) := by
    unfold W Q
    rw [←exp_add,←exp_add,exp_le_exp,show (8*κ)⁻¹=8*c by unfold c rate; field_simp; ring]
    linarith only [mul_le_mul_of_nonneg_left (sum_geom z) pc.le]
  calc
    _ ≤ A * (exp (2*c)*W*exp ((8*κ)⁻¹*Q)) * F :=
      mul_le_mul_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_left g pA)) pF
    _ = A * exp (2*c) * W * (exp ((8*κ)⁻¹*Q)*F) := by ring
    _ ≤ A * exp (2*c) * W * (broaden^4*H) :=
      mul_le_mul_of_nonneg_left (four_broaden hk u hu z) (by positivity)
    _ = _ := by dsimp only [A,W,reserve,c,H]; ring

end UV.BandExchange
