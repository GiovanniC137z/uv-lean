import UV.NormalModeReadout

/-! Independence of realisation. The normal precision alone fixes every entry of the complex adjoint covariance, including the average. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NormalCovariance
open UV.SectorPlane UV.NormalPrecision UV.RootMagneticPhysicalFourier UV.RevisionSpectrum
variable {d : ℕ} {z L : ℝ}



open scoped ComplexConjugate
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {p : OSFourSpace} {X : (Fin d → ℝ) → OSFourSpace → K}

def InverseSymbol (p : OSFourSpace) (X : (Fin d → ℝ) → OSFourSpace → K) : Prop :=
  ∀ r s u v, inner ℂ (X s v) (X r u) = (⟪u,projected p v⟫:ℂ) *
    (∫ k,wave (‖p‖^2) (WithLp.toLp 2 r - WithLp.toLp 2 s) k ∂physicalMomentumMeasure (Normal d))

def rescaled (p : OSFourSpace) (X : (Fin d → ℝ) → OSFourSpace → K)
    (r : Fin d → ℝ) (u : OSFourSpace) := weight (‖p‖^2) d • X r u

omit [CompleteSpace K] in
theorem inverse_covariance (hp : p≠0) (h : InverseSymbol p X)
    (r s : Fin d → ℝ) (u v : OSFourSpace) :
    inner ℂ (rescaled p X s v) (rescaled p X r u) =
      ((⟪u,projected p v⟫/(2*‖p‖^2) * exp (-‖p‖^2*∑ i,|r i-s i|):ℝ):ℂ) := by
  unfold rescaled
  rw [←Complex.coe_smul,←Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,h,inverses (sqpos hp)]
  simp only [←Complex.ofReal_mul]
  congr 1
  rw [←mul_assoc,←sq,rescale (sqpos hp)]
  change _ * (⟪u,projected p v⟫ * (exp (-‖p‖^2*∑ i,|r i-s i|) / _)) = _
  have hz := sqpos hp
  field_simp

local instance realScalar : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

omit [CompleteSpace K] in
theorem inverse_int (hp : p≠0) (h : InverseSymbol p X) (L : ℝ) (u : OSFourSpace) :
    Integrable (fun r => rescaled p X r u) (box L d) := by
  apply feature_int (‖p‖^2) L (D:=⟪u,projected p u⟫/(2*‖p‖^2))
  intro r s
  rw [real_inner_comm,real_inner_eq_re_inner ℂ,inverse_covariance hp h]
  rfl

theorem inverse_average (hp : p≠0) (h : InverseSymbol p X) (hL : 0<L)
    (u v : OSFourSpace) :
    inner ℂ (average L (fun s => rescaled p X s v))
      (average L (fun r => rescaled p X r u)) =
        ((⟪u,projected p v⟫/(2*‖p‖^2)*wilsonVisitMultiplier L (‖p‖^2)^d:ℝ):ℂ) := by
  have aux (r : Fin d → ℝ) :
      inner ℂ (∫ s,rescaled p X s v ∂box L d) (rescaled p X r u) =
        ((⟪u,projected p v⟫/(2*‖p‖^2) * (∫ s, exp (-‖p‖^2*∑ i,|r i-s i|) ∂box L d):ℝ):ℂ) := by
    rw [←inner_conj_symm,←integral_inner (inverse_int hp h L v),←integral_conj,
      ←integral_const_mul,←integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by dsimp only; rw [inner_conj_symm,inverse_covariance hp h]
  unfold average
  rw [←Complex.coe_smul,←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← integral_inner (inverse_int hp h L u)]
  simp_rw [aux]
  rw [integral_complex_ofReal,integral_const_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ←cube hL]
  congr 1
  ring

end UV.NormalCovariance
