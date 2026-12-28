import UV.ExchangeDepthHeat
import UV.ExchangeDepthJacobian
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrate all three independent heat densities, the base and winding. Only one stationary inverse power remains. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.density_cap from UV.SwitchedReturnHeat
variable {L : ℝ}

def liftHeat (κ : ℝ) (u : Fin 4→ℝ) (y : ExchangeShape) :=
  ∏ i : Fin 3,heat (2*κ) (u i.castSucc) (y i)

def markBudget (κ L : ℝ) (u : Fin 4→ℝ) (q : CrossMarks) :=
  orderedHopWindingGaussian (rate κ) L 0 q.1 *
    (1 * liftHeat κ u q.2.2)

def heatC (κ : ℝ) (j : ℕ) :=
  reserve κ j * ((4*π*(2*κ))^(3/2:ℝ))⁻¹

theorem heatC_pos (hk : 0<κ) (j : ℕ) : 0<heatC κ j :=
  mul_pos (reserve_pos hk _) (by positivity)

theorem mass_lifts (hk : 0<κ) {u : Fin 4→ℝ} (hu : ∀ i,0<u i) :
    (∫ y,liftHeat κ u y)=1 := by
  let f (i : Fin 3) (z : Spatial) := heat (2*κ) (u i.castSucc) z
  have h (i : Fin 3) : (∫ z,f i z)=1 := twoBand_displacement_density_mass
    (sqrt_pos.mpr (mul_pos (by positivity) (hu _)))
  change (∫ y : ExchangeShape,∏ i,f i (y i))=_
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin 3 => Spatial) f]
  simp [h]

theorem markBudget_nn (κ L : ℝ) (u : Fin 4→ℝ) (q : CrossMarks) : 0≤markBudget κ L u q :=
  mul_nonneg (exp_nonneg _) (mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => heat_nn ..))

theorem mark_mass (hk : 0<κ) (hL : 0<L) :
    ∃ M : ℝ,0≤M ∧ ∀ u : Fin 4→ℝ,(∀ i,0<u i) →
      Integrable (markBudget κ L u) (crossMarksLaw L) ∧
      (∫ q,markBudget κ L u q ∂crossMarksLaw L)=M := by
  let W := orderedHopWindingGaussian (rate κ) L 0
  let ν := returnCellLaw (2*π/L)
  have nn (k) : 0≤W k := exp_nonneg _
  have i : Integrable W Measure.count := integrable_count_iff.mpr
    ((orderedHop_winding_summable (rate_pos hk) hL 0).congr fun k => (Real.norm_of_nonneg (nn k)).symm)
  refine ⟨(∫ k,W k ∂Measure.count)*((∫ _ : Spatial,(1:ℝ) ∂ν)*1),
    mul_nonneg (integral_nonneg nn) (mul_nonneg (integral_nonneg fun _=>zero_le_one) zero_le_one),?_⟩
  intro u hu
  have mass := mass_lifts hk hu
  have h : Integrable (liftHeat κ u) := Integrable.of_integral_ne_zero (by rw [mass]; norm_num)
  refine ⟨i.mul_prod ((integrable_const (μ:=ν) (1:ℝ)).mul_prod h),?_⟩
  change (∫ q,W q.1*((1:ℝ)*liftHeat κ u q.2.2) ∂Measure.count.prod (ν.prod volume))=_
  rw [integral_prod_mul W (fun a : Spatial × ExchangeShape => (1:ℝ)*liftHeat κ u a.2),
    integral_prod_mul (fun _ : Spatial => (1:ℝ)) (liftHeat κ u),mass]

theorem heat_triangle (hk : 0<κ) {L : ℝ} (flip : Bool) (q : Cross T)
    (hu : ∀ i,depth flip q i∈Ioc (0:ℝ) 1) (j : ℕ) :
    length4 (step L q)^j * spatial L κ flip q ≤
      (heatC κ j * (depth flip q 3)^(-(3/2):ℝ))*markBudget κ L (depth flip q) q.2.2 := by
  let u := depth flip q
  let W := orderedHopWindingGaussian (rate κ) L 0 (wind q)
  let K := ((4*π*(2*κ))^(3/2:ℝ))⁻¹
  have e : exp (-rate κ * ‖∑ i,step L q i‖^2)=W := by
    rw [loop_closes]
    simp [W,orderedHopWindingGaussian]
  have v := wind_reserve hk j u hu (step L q)
  rw [e] at v
  have split : ∏ i,heat (2*κ) (u i) (step L q i) =
      liftHeat κ u (shape q) * heat (2*κ) (u 3) (step L q 3) := by
    simp [Fin.prod_univ_four,liftHeat,Fin.prod_univ_three,step,exchangeEdges]
  rw [split] at v
  have c : heat (2*κ) (u 3) (step L q 3) ≤ K*(u 3)^(-(3/2):ℝ) :=
    UV.ClosedReturn.density_cap (by positivity) (hu _).1 le_rfl _
  have h : 0≤liftHeat κ u (shape q) := Finset.prod_nonneg fun _ _ => heat_nn ..
  apply v.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c h)
    (mul_nonneg (reserve_pos hk j).le (show 0≤W from exp_nonneg _))).trans_eq
  dsimp only [K,W,markBudget,heatC,u,shape,wind]
  ring

end UV.BandExchange
