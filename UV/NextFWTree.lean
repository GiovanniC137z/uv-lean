import UV.NextFWSpin
import UV.TrialLines

/-! Spacelike canonical photon tree on one support. The positive height
and the fixed pole unit are those of the directed propagator. A running
unit is never assigned on the zero-carrier hyperplane. -/
noncomputable section
namespace UV.SectorPlane.Elastic
open UV.Carrier Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] (d : Plane E) (ε : Evolution)
local notation "G" => lorentzMetricDiagonal

def pairing (j k : Fin 4 → ℂ) := ∑ i,G i*j i*k i
def branch := Complex.I * (d.eta ε : ℂ)

/-- A single ordered assignment before extracting its common branch
coefficient. Both ordinary vertices and the canonical numerator use the
same branch. The momentum variable is the real invariant t. -/
def orderedTree (a M e t:ℝ) (h:Height) (j k:Fin 4 → ℂ) : ℂ :=
  (-branch d ε * e)^2 *
    (quotientCharacterEquiv (d.oqedFactor ε h a M t 0
      (-branch d ε * pairing j k))).1

def extract (a M e t:ℝ) (h:Height) (j k:Fin 4 → ℂ) :=
  (orderedTree d ε a M e t h j k + orderedTree d ε a M e t h k j) /
    ((Nat.factorial 2:ℂ)*branch d ε)

theorem assignments (a M e t:ℝ) (h:Height) (j k:Fin 4 → ℂ) :
    extract d ε a M e t h j k = orderedTree d ε a M e t h j k / branch d ε := by
  have swap : pairing k j = pairing j k := Finset.sum_congr rfl fun _ _ => by ring
  rw [extract,orderedTree,orderedTree,swap]
  norm_num [Nat.factorial]
  ring

theorem elastic_amplitude (a M e:ℝ) {t:ℝ} (ht:t<0) (U V W X:States) (s r:Pair) :
    Tendsto (fun h => extract d ε a M e t h (J U V s) (J W X r))
      poleBoundaryHeights (𝓝 (amp e (kernel a M (-t)) t U V W X s r)) := by
  let j := J U V s
  let k := J W X r
  let b := branch d ε
  have sq : b^2= -1 := by
    have u : (d.eta ε : ℂ)^2=1 := by exact_mod_cast d.eta_sq ε
    unfold b branch
    rw [mul_pow,u,Complex.I_sq,mul_one]
  have bn : b≠0 := by intro h;rw [h] at sq;norm_num at sq
  have root : stableShellBoundaryRoot (d.eta ε) (t-M^2) = (Real.sqrt (-t+M^2):ℂ) := by
    rw [stableShellBoundaryRoot,Real.sqrt_eq_zero_of_nonpos (show t-M^2≤0 by nlinarith [sq_nonneg M]),
      Complex.ofReal_zero,mul_zero,sub_zero,neg_sub]
    rw [sub_eq_neg_add]
  have f : Complex.exp ((a:ℂ)*((M:ℂ)-stableShellBoundaryRoot (d.eta ε) (t-M^2))) =
      (kernel a M (-t):ℂ) := by
    rw [root,kernel,depthProfile,Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  have tr := (d.oqed_factor_boundary ε a M t 0 (-b * pairing j k) ht.ne).fst_nhds
  rw [f,sub_zero] at tr
  simp_rw [assignments]
  refine Tendsto.congr' (Eventually.of_forall fun _=>rfl)
    (((tr.const_mul ((-b * (e:ℂ))^2)).div_const b) |>.trans_eq ?_)
  apply congrArg nhds
  change (-b*(e:ℂ))^2 * (-b*pairing j k * (kernel a M (-t):ℂ)*(t:ℂ)⁻¹) / b =
    ((e^2*kernel a M (-t)/t:ℝ):ℂ)*pairing j k
  rw [mul_pow,neg_sq,sq]
  push_cast
  field_simp

end UV.SectorPlane.Elastic
