import UV.TrialProfile
import UV.LockedMassiveLines
import UV.DirectedElectronShell

/-! The two auxiliary lines, at a common positive height on a fixed
plane. The carrier factor for the Maxwell line includes the minus sign
from its quadratic action. The pointwise boundary result excludes poles. -/
noncomputable section
open Filter UV.Carrier
open scoped Topology UV.SectorPlane
namespace UV.SectorPlane

theorem oqed_spacelike (a M : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    oqedTimelikeNumerator a M (-(u:ℂ)) = (kernel a M u:ℂ) := by
  rw [oqedTimelikeNumerator,sub_neg_eq_add,add_comm,←Complex.ofReal_add,
    principalSqrt_ofReal (by positivity),kernel,depthProfile]
  push_cast
  congr 1
  ring

def euclideanPhoton (a M : ℝ) (k : DiracMomentum) : DiracMatrix :=
  ((kernel a M (‖k‖^2) / ‖k‖^2:ℝ):ℂ) • 1

theorem oqed_euclidean (a M : ℝ) {m : ℝ} (hm : 0 < m)
    (k : DiracMomentum) (hk : k ≠ 0) :
    let S := dressedDiracPropagator a M m k
    let F := oqedTimelikeNumerator a M (-((‖k‖^2:ℝ):ℂ))
    S = (F / ((‖k‖^2 + m^2:ℝ):ℂ)) •
      ((-Complex.I) • diracSlash k + (m:ℂ) • (1:DiracMatrix)) ∧
    dressedDiracSymbol a M m k * S = 1 ∧ S * dressedDiracSymbol a M m k = 1 ∧
    ((‖k‖^2:ℝ):ℂ) • euclideanPhoton a M k = F • (1:DiracMatrix) := by
  dsimp only
  rw [oqed_spacelike a M (sq_nonneg _)]
  refine ⟨?_,dressedDiracSymbol_mul_propagator a M hm k,dressedDiracPropagator_mul_symbol a M hm k,?_⟩
  · rw [dressedDiracPropagator,freeDiracPropagator,smul_smul,div_eq_mul_inv]
    rfl
  · rw [euclideanPhoton,Complex.ofReal_div,smul_smul,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]

variable {E : Type*} [NormedAddCommGroup E]
  (d : Plane E) (ε : Evolution) (h : Height)

def Plane.oqedFactor (a M w b : ℝ) (C : ℂ) :=
  directed C * d.oqedDirectedNumerator ε h a M w * d.poleInverse ε h (w-b)

theorem Plane.oqed_factor_characters (a M w b : ℝ) (C : ℂ) :
    let F := oqedTimelikeNumerator a M (d.shiftedShellCoefficient ε h w)
    let Z := C * F / (d.shiftedShellCoefficient ε h w - (b:ℂ))
    quotientCharacterEquiv (d.oqedFactor ε h a M w b C) = (Z,star Z) := by
  have hs : d.shiftedShellCoefficient ε h (w-b) = d.shiftedShellCoefficient ε h w - (b:ℂ) := by
    simp only [Plane.shiftedShellCoefficient,Complex.ofReal_sub]
    ring
  dsimp only
  rw [←hs,Plane.oqedFactor,Plane.oqedDirectedNumerator,d.pole_inverse_complex,
    ←directed_mul,←directed_mul,directed_characters,div_eq_mul_inv]
  rfl

theorem Plane.oqed_factor_boundary (a M w b : ℝ) (C : ℂ) (hw : w ≠ b) :
    let F := Complex.exp ((a:ℂ)*((M:ℂ)-stableShellBoundaryRoot (d.eta ε) (w-M^2)))
    let Z := C * F * ((w-b:ℝ):ℂ)⁻¹
    Tendsto (fun t => quotientCharacterEquiv (d.oqedFactor ε t a M w b C))
      poleBoundaryHeights (𝓝 (Z,star Z)) := by
  dsimp only
  have hn := (d.oqed_numerator_boundary ε a M w).fst_nhds
  have hp := d.pole_coefficient_off_shell_limit ε (sub_ne_zero.mpr hw)
  have hh := (hn.const_mul C).mul hp
  refine (hh.prodMk_nhds (continuous_star.continuousAt.tendsto.comp hh)).congr fun t => ?_
  simp only [Function.comp_apply,Plane.oqedFactor,Plane.oqedDirectedNumerator,
    d.pole_coefficient_eq_inv,d.pole_inverse_complex,←directed_mul,directed_characters]
  rfl

theorem Plane.oqed_lines [NormedSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Fin 4 → Matrix ι ι ℂ) (a M m : ℝ) (q : MassiveMomentum)
    (hq : q.1 ≠ 0) (i j : ι) (u v : ConeUnitDirection) :
    let w := shellSquare q.1 q.2
    let N := Complex.I * ((d.eta ε * axialSign q.1 : ℝ) : ℂ)
    let G := (coneCovector (WithLp.ofLp u.val) (WithLp.ofLp v.val) : ℂ)
    let S := diagonalCliffordSlash γ (fun l => (lorentzComponents q l : ℂ))
    let T := (S + (m:ℂ) • (1:Matrix ι ι ℂ)) i j
    let F := d.oqedDirectedNumerator ε h a M w
    ‖(d.runningUnit q.1 hq:E)‖ = 1 ∧
    ‖d.epsilonVector h‖⁻¹ • d.epsilonVector h = (d.poleUnit:E) ∧
    directed N * directed (T * (quotientCharacterEquiv
      (F * d.poleInverse ε h (w-m^2))).1) = d.oqedFactor ε h a M w (m^2) (N*T) ∧
    F * directed ((axialSign q.1 : ℂ) * d.maxwellCoefficient ε h 1 u v q) =
      d.oqedFactor ε h a M w 0 (-N*G) := by
  intro w N G S T F
  refine ⟨(d.runningUnit q.1 hq).property,d.epsilonVector_direction h,?_,?_⟩
  · simp only [Plane.oqedFactor,F,Plane.oqedDirectedNumerator,d.pole_inverse_complex,
      ←directed_mul,directed_characters,mul_assoc]
    rfl
  · simp only [Plane.oqedFactor,F,Plane.oqedDirectedNumerator,Plane.maxwellCoefficient,
      d.pole_coefficient_eq_inv,d.pole_inverse_complex,←directed_mul,Complex.ofReal_one,
      sub_self,zero_mul,sub_zero,N,G,w,Complex.ofReal_mul,Plane.shiftedShellCoefficient]
    congr 1
    ring

end UV.SectorPlane
