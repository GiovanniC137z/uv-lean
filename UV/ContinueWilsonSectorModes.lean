import UV.ContinueWilsonFreeSymbol
import UV.ContinuationVectorialPole

/-! Lifting the angular Wilson Fourier modes back to the selected affine
sector plane. Component zero is the GT coordinate along the fixed unit
pole vector. Spatial components retain the three unit coordinate readouts. -/

noncomputable section
open Real Finset
open scoped RealInnerProductSpace
open UV.ExtendCurvaturePotential (Torus torusCharacter)
open UV.FurtherCurvatureShell (TorusMode)
namespace UV.SectorPlane

private instance sectorWilsonPeriod : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩

def wilsonChartTorus (X₀ : ℝ) (x : Spatial) : Torus :=
  Fin.cons (X₀ : AddCircle (2*π)) (fun i => ((x i : ℝ) : AddCircle (2*π)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Plane.wilsonTorus (diamond : Plane E) (X : E) (x : Spatial) : Torus :=
  wilsonChartTorus ⟪(diamond.poleUnit : E),X⟫ x

theorem Plane.wilson_locked_torus (diamond : Plane E) (X₀ : ℝ) (x : Spatial) :
    diamond.wilsonTorus (diamond.embedGTL X₀ x).1 x =
      wilsonChartTorus X₀ x + wilsonAxisDisplacement 0 diamond.b_s := by
  have ht : ⟪(diamond.poleUnit : E),(diamond.embedGTL X₀ x).1⟫ = X₀+diamond.b_s := by
    rw [diamond.affine_fourier_pairing]; simp [Plane.poleUnit,diamond.inner_carrier_self]
  unfold Plane.wilsonTorus
  rw [ht]
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [wilsonChartTorus,wilsonAxisDisplacement,Pi.add_apply]
  · simp [wilsonChartTorus,wilsonAxisDisplacement,Pi.add_apply]

/-- Only the GT-frequency component multiplies the affine offset. -/
theorem Plane.wilson_locked_character (diamond : Plane E) (X₀ : ℝ) (x : Spatial) (k : TorusMode) :
    torusCharacter k (diamond.wilsonTorus (diamond.embedGTL X₀ x).1 x) =
    torusCharacter k (wilsonChartTorus X₀ x) * Complex.exp ((((k 0:ℝ)*diamond.b_s:ℝ):ℂ)*Complex.I) := by
  rw [diamond.wilson_locked_torus,wilson_torus_character_shift]

/-- Any balanced family loses precisely its common affine-offset phase,
including families containing a zero GT-frequency on individual legs. -/
theorem Plane.wilson_balanced_characters (diamond : Plane E) {n : ℕ} (X₀ : Fin n → ℝ)
    (x : Fin n → Spatial) (k : Fin n → TorusMode) (hbal : ∑ i,k i 0 = 0) :
    (∏ i,torusCharacter (k i) (diamond.wilsonTorus (diamond.embedGTL (X₀ i) (x i)).1 (x i))) =
      ∏ i,torusCharacter (k i) (wilsonChartTorus (X₀ i) (x i)) := by
  simp_rw [diamond.wilson_locked_character,prod_mul_distrib,←Complex.exp_sum,←sum_mul,
    ←Complex.ofReal_sum,←sum_mul,←Int.cast_sum,hbal]
  simp

/-- For an aligned carrier mode, the regulator vector and its actual
pairing use the same pole unit before either directed character is taken. -/
theorem Plane.wilson_regulator_pairing (diamond : Plane E) (height : Height) (k : TorusMode) :
    ⟪(k 0:ℝ) • (diamond.poleUnit : E),diamond.epsilonVector height⟫ = (k 0:ℝ)*(height:ℝ) := by
  simp [Plane.epsilonVector,Plane.poleUnit,real_inner_smul_left,real_inner_smul_right,diamond.inner_carrier_self,mul_comm]

/-- Pairing with the running unit retains only its axial orientation.
This unit requires a nonzero GT mode. -/
theorem Plane.wilson_running_regulator (diamond : Plane E) (height : Height) (k : TorusMode)
    (hk : (k 0:ℝ)≠0) :
    ⟪(diamond.runningUnit (k 0:ℝ) hk : E),diamond.epsilonVector height⟫ =
      axialSign (k 0:ℝ)*(height:ℝ) := by
  simp [Plane.runningUnit,Plane.epsilonVector,Plane.poleUnit,real_inner_smul_left,
    real_inner_smul_right,diamond.inner_carrier_self,mul_comm]

omit [InnerProductSpace ℝ E] in
/-- The two characters of the *Lorentzian* carrier denominator at
positive regulator height on this lattice. Hop orientation never enters
the sector/evolution sign η. -/
theorem Plane.wilson_mode_pole_characters (diamond : Plane E) (ε : Evolution) (height : Height)
    (k : TorusMode) (m : ℝ) :
    let spatial : Spatial := WithLp.toLp 2 (fun i => (k i.succ:ℝ))
    let D := shellSquare (k 0:ℝ) spatial - m^2
    UV.Carrier.quotientCharacterEquiv (diamond.poleDenominator ε height D) =
      ((D:ℂ)+Complex.I*((diamond.eta ε*(height:ℝ):ℝ):ℂ),
       (D:ℂ)-Complex.I*((diamond.eta ε*(height:ℝ):ℝ):ℂ)) := by
  intro spatial D
  simp [Plane.poleDenominator,directed,sub_eq_add_neg]

end UV.SectorPlane
