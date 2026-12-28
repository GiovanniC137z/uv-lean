import UV.ExchangeDepthPeriod

/-! The one-winding displacement integral is the four-vertex torus kernel with the three independent cell positions integrated out. -/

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
variable {L : ℝ} {u : Fin 4→ℝ}

def windFactor (κ L : ℝ) (u : Fin 4→ℝ) (w : OrderedHopWinding) :=
  heatC κ 0*(u 3)^(-(3/2):ℝ)*orderedHopWindingGaussian (rate κ) L 0 w

theorem unfolded_budget (hk : 0<κ) (hu : ∀ i,u i∈Ioc (0:ℝ) 1)
    (L : ℝ) (w : OrderedHopWinding) (z : ExchangeShape) :
    envelope κ u (freeTurn L w z) ≤ windFactor κ L u w*liftHeat κ u z := by
  let V := freeTurn L w z
  let W := orderedHopWindingGaussian (rate κ) L 0 w
  let K := ((4*π*(2*κ))^(3/2:ℝ))⁻¹
  have e : exp (-rate κ * ‖∑ i, V i‖^2)=W := by simp [V,W,free_size,orderedHopWindingGaussian]
  have b := wind_reserve hk 0 u hu V
  rw [pow_zero,one_mul,e] at b
  have split : ∏ i,heat (2*κ) (u i) (V i) =
      liftHeat κ u z * heat (2*κ) (u 3) (V 3) := by
    simp [Fin.prod_univ_four,liftHeat,Fin.prod_univ_three,V,freeTurn,turn,orderedHopSpatialIncrements]
  rw [split] at b
  have c : heat (2*κ) (u 3) (V 3) ≤ K*(u 3)^(-(3/2):ℝ) :=
    UV.ClosedReturn.density_cap (by positivity) (hu _).1 le_rfl _
  have h : 0≤liftHeat κ u z := Finset.prod_nonneg fun _ _ => heat_nn ..
  apply b.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c h)
    (mul_nonneg (reserve_pos hk _).le (show 0≤W from exp_nonneg _))).trans_eq
  unfold windFactor heatC
  dsimp only [K,W]
  ring

theorem vertex_unfold (hk : 0<κ) (hL : 0<L) (hu : ∀ i,u i∈Ioc (0:ℝ) 1)
    (base : Spatial) (F : QuadEdge→ℂ) (mf : Measurable F) (bd : ∀ z,‖F z‖≤envelope κ u z) :
    (∫ v in orderedHopSpatialCell L 3,∑' k : Fin 4 → OrderedHopWinding,
      F (turn (fun j => orderedHopSpatialIncrements 0 (twoBandRawDifferences base v) j+
        orderedHopLattice L (k j)))) =
      ∑' w,∫ z,F (freeTurn L w z) := by
  have mass := mass_lifts hk (u:=u) (fun i=>(hu i).1)
  have hi : Integrable (liftHeat κ u) := Integrable.of_integral_ne_zero (by rw [mass]; norm_num)
  have g (w) (z) : ‖F (freeTurn L w z)‖ ≤ windFactor κ L u w*liftHeat κ u z :=
    (bd _).trans (unfolded_budget hk hu L w z)
  have i (w) : Integrable (fun z => F (freeTurn L w z)) :=
    (hi.const_mul _).mono' (mf.comp (turn_cont.comp
      (spatial_increments_cont _)).measurable).aestronglyMeasurable (.of_forall (g w))
  have s : Summable (windFactor κ L u) :=
    (orderedHop_winding_summable (rate_pos hk) hL 0).mul_left _
  have hs : Summable (fun w => ∫ z,‖F (freeTurn L w z)‖) := by
    refine s.of_nonneg_of_le (fun _ => integral_nonneg fun _=>norm_nonneg _) ?_
    intro w
    exact (integral_mono (i w).norm (hi.const_mul _) (g w)).trans_eq
      (by rw [integral_const_mul,mass,mul_one])
  exact twoBand_raw_vertex_winding_unfold (n:=3) hL base (fun z => F (turn z))
    (mf.comp turn_cont.measurable)
    (fun v => lattice_entry hk hL (u:=u) (fun i=>(hu i).1) bd (orderedHopSpatialIncrements 0 v)) i hs

end UV.BandExchange
