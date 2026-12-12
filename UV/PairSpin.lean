import UV.RelativePairTail
import UV.PauliCutSpin

/-! Spin sums on one reconstructed sector plane. Axis three is index 2.
The two scalar cut values do not make a choice of the sector pole. -/
noncomputable section
namespace UV.RelativePair
open Matrix Real UV.PauliCut
open scoped Matrix ComplexConjugate

def rim (plus : Bool) (r S : ℝ) :=
  Complex.exp (((if plus then -r else r) * √S : ℝ) * Complex.I)

theorem phase (plus : Bool) (r S : ℝ) : ‖rim plus r S‖ = 1 := by
  unfold rim
  simp [Complex.norm_exp]

theorem scalar_row {x : ℝ} (hx : 0≤x) (hx' : x≤1) :
    PauliCut.row (large x) (small x) timeMatrix = (-(speed x:ℂ)) • pauli 2 := by
  rw [←(mixing_identities hx hx').2.2]
  simp [PauliCut.row,positiveFrame,negativeFrame,timeMatrix,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromBlocks_mul_fromRows,fromCols_mul_fromRows,pauli_hermitian,smul_smul]
  simp only [←Complex.coe_smul,←neg_smul,←add_smul]
  congr 1
  push_cast
  ring

def spatial (m E a : ℝ) (i : Fin 3) : Two :=
  let x := m/E
  let B := PauliCut.row (large x) (small x)
  B (alphaMatrix i) + (if i=2 then (2*a*m*E*speed x : ℝ) else 0 : ℝ) • B timeMatrix

theorem reduced {m E : ℝ} (hm : 0<m) (hE : m≤E) (a : ℝ) (i : Fin 3) :
    (2*(E:ℂ)) • spatial m E a i =
      (if i=2 then ((2*m*(1+2*a*m^2-a*(4*E^2)/2):ℝ):ℂ) else 2*E) • pauli i := by
  have he := hm.trans_le hE
  have hx : 0≤m/E := by positivity
  have hu := (div_le_one he).2 hE
  unfold spatial
  dsimp only
  rw [(polarized_rows hx hu i).1,scalar_row hx hu]
  split
  · rename_i h
    subst i
    simp only [←Complex.coe_smul,smul_smul,←add_smul]
    congr 1
    have hv : speed (m/E)^2 = 1-(m/E)^2 := sq_sqrt (by nlinarith)
    push_cast
    have hc := congrArg Complex.ofReal hv
    push_cast at hc
    have hn : (E:ℂ) ≠ 0 := by exact_mod_cast he.ne'
    linear_combination (norm:= (field_simp;ring)) (-4*(E:ℂ)^2*a*m)*hc
  · simp

def current (h : ℂ) (e m E a : ℝ) (i : Fin 3) : Two :=
  ((e:ℂ)*h*magnetic m a (4*E^2)) • ((2*(E:ℂ)) • spatial m E a i)

theorem spin_sum {m E : ℝ} (hm : 0<m) (hE : m≤E) (e a : ℝ) {h : ℂ}
    (hh : ‖h‖=1) (i : Fin 3) :
    2*intensity (current h e m E a i) =
      if i=2 then 8*e^2*m^2*electric m a (4*E^2)^2
      else 2*e^2*(4*E^2)*magnetic m a (4*E^2)^2 := by
  have iden (z : ℂ) : intensity (z • pauli i) = ‖z‖^2 := by
    simpa [Complex.sq_norm] using orthogonal_intensities i z 0
  rw [current,reduced hm hE,smul_smul,iden]
  split <;> simp only [norm_mul,hh,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,electric,
    Complex.norm_ofNat] <;> ring

theorem phase_space {m E : ℝ} (hm : 0<m) (hE : m≤E) (e a : ℝ) {h : ℂ}
    (hh : ‖h‖=1) :
    let S := 4*E^2
    (∑ i : Fin 3, 2*intensity (current h e m E a i)) *
      (√(1-4*m^2/S)/(8*π)) / (6*π*S) = density e m a S := by
  have he := hm.trans_le hE
  simp only [spin_sum hm hE e a hh,Fin.sum_univ_succ,density]
  norm_num [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  field_simp
  ring


theorem gordon {m E : ℝ} (hm : 0<m) (hE : m≤E) (a : ℝ) (i : Fin 3) :
    let B := PauliCut.row (large (m/E)) (small (m/E))
    spatial m E a i = (1+2*(a:ℂ)*m^2) • B (alphaMatrix i) +
      ((-2*(a:ℂ)*m^2)*(E/m)) • B (spaceMatrix i) := by
  have he := hm.trans_le hE
  have hx : 0≤m/E := by positivity
  have hu := (div_le_one he).2 hE
  have hn : (E:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hn' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  apply (smul_right_injective Two (show 2*(E:ℂ) ≠ 0 by simp [hn]))
  dsimp only
  rw [reduced hm hE,(polarized_rows hx hu i).1,(polarized_rows hx hu i).2.1]
  simp only [smul_smul,←add_smul]
  congr 1
  split <;> push_cast <;> field_simp <;> ring

theorem factors {m : ℝ} (hm : 0<m) (S a : ℝ) (h : ℂ) :
    let F₁ := h * magnetic m a S * (1+2*(a:ℂ)*m^2)
    let F₂ := -2*(a:ℂ)*m^2*h*magnetic m a S
    F₁+F₂ = h*magnetic m a S ∧ F₁+S/(4*(m:ℂ)^2)*F₂ = h*electric m a S := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  dsimp only [electric]
  push_cast
  constructor <;> field_simp <;> ring

theorem positive_density {m S : ℝ} (hm : 0<m) (hS : 4*m^2 ≤ S) (e a : ℝ) :
    0 ≤ density e m a S ∧
    ∀ h : ℂ, ‖h‖ = 1 →
    (∑ i : Fin 3, 2*intensity (current h e m (√S/2) a i)) *
      (√(1-4*m^2/S)/(8*π)) / (6*π*S) = density e m a S := by
  have hs : 0<S := lt_of_lt_of_le (by positivity) hS
  refine ⟨by unfold density; positivity,fun h hh => ?_⟩
  have he : m ≤ √S/2 := by nlinarith [sq_sqrt hs.le,sqrt_nonneg S]
  have w := phase_space hm he e a hh
  dsimp only at w
  rwa [show 4*(√S/2)^2=S by nlinarith [sq_sqrt hs.le]] at w


end UV.RelativePair
