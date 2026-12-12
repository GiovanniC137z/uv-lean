import UV.ContinueFourierHoppingTorusPhoton
import UV.ThermalFinishWick

/-! The two channel Gram matrix is precisely the projected torus
propagator, with no cross covariance. The auxiliary frequency weights
used to obtain L² bounds cancel and leave the physical signed pulse. -/
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace UV.SectorPlane.Instantaneous

def polar (i a : Port) (p : Spatial) : ℝ := match i,a with
  | none,none => 1
  | some j,some k => orderedSpatialProjector k j p
  | _,_ => 0

def probe (δ : Fin 3 → ℝ) (i : Port) (x : TwoBandPoint) (w : OrderedTorusTransfer) :=
  OrderedTwoBandPath.spatialWave (orderedTorusMomentum δ w.1) x.2 *
    match i with
    | none => hoppingPulse w.2 x.1
    | some _ => openingFourierWave w.2 x.1

theorem signed_interval (δ : Fin 3 → ℝ) (x : Spatial) (t s : ℝ) (w : OrderedTorusTransfer) :
    probe δ none (t,x) w - probe δ none (s,x) w =
      OrderedTwoBandPath.spatialWave (orderedTorusMomentum δ w.1) x *
        ∫ u in s..t, openingFourierWave w.2 u := by
  have h := opening_fourier_wave_continuous w.2
  simp only [probe,←mul_sub,hoppingPulse]
  rw [intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable (μ:=volume) 0 t) (h.intervalIntegrable (μ:=volume) 0 s)]

theorem raw_bare (δ : Fin 3 → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (i a : Port) (s : Site) (w : OrderedTorusTransfer) :
    raw δ b i a s w =
      (sqrt (b*(kind i).torusBare δ s.1 w)*polar i a (orderedTorusMomentum δ w.1)) • probe δ i s.2 w := by
  cases i <;> cases a
  · rw [scalar_readout δ hb]
    simp only [kind,torus_bare_formula,polar,probe,Complex.real_smul,mul_one,mul_assoc]
  · simp [raw,portFactor,polar]
  · simp [raw,portFactor,polar]
  · simp only [raw,kind,portFactor,OrderedPhotonKind.torusBare,torusCarrierWeight,div_one,polar,
      probe,Complex.real_smul,Complex.ofReal_mul]
    ring

def bare (δ : Fin 3 → ℝ) (r : ℝ) (i j : Port) (w : OrderedTorusTransfer) : ℝ :=
  match i,j with
  | none,none => OrderedPhotonKind.coulomb.torusBare δ r w
  | some a,some c => OrderedPhotonKind.transverse.torusProjected δ r a c w
  | _,_ => 0

/-- The exact integrand of each Wick contraction before routing, including
the zero-mode exclusion, the two exponential readouts and the projector. -/
theorem line_formula (δ : Fin 3 → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (i j : Port) (r : Depth) (x y : TwoBandPoint) (w : OrderedTorusTransfer) :
    line δ b i j (r,x) (r,y) w =
      b*bare δ r i j w * ⟪probe δ i x w,probe δ j y w⟫ := by
  let D := fun k => sqrt (b*(kind k).torusBare δ r w)
  let p := orderedTorusMomentum δ w.1
  have hd (k) : (D k)^2 = b*(kind k).torusBare δ r w :=
    Real.sq_sqrt (mul_nonneg hb ((kind k).torusBare_nonneg _ _ _))
  have hc : D i * D j * (∑ a, polar i a p * polar j a p) = b*bare δ r i j w := by
    rw [Fintype.sum_option]
    cases i <;> cases j <;> simp [polar,bare,projector_gram,OrderedPhotonKind.torusProjected]
    · rw [←sq]; exact hd none
    · rename_i i j
      rw [show D (some j) = D (some i) from rfl,←sq,hd]
      simp [kind,p,mul_assoc]
  rw [←hc,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [raw_bare δ hb,raw_bare δ hb,real_inner_smul_left,real_inner_smul_right]
  dsimp only [D,p]
  ring

end UV.SectorPlane.Instantaneous
