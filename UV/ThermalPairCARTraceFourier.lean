import UV.ThermalPairCARTraceWick
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fourier coefficient of the actual free time-ordered fermion trace at
half-integer Matsubara frequencies. The Fourier sign matches the
selected-plane Euclidean propagator used by the thermal graph bounds. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open Real UV.SectorPlane

/-- Positive-time branch on its physical interval. -/
def forwardTime (β d m : ℝ) (i j : PairFermionMode) (τ : ℝ) : ℂ :=
  if h : 0≤τ ∧ τ≤β then splitTrace h.1 h.2 d m (mode false i) (mode true j) else 0

/-- Both the particle and the antiparticle use the unshifted half-odd
integer thermal frequency lattice in their own orientation. -/
theorem fermion_phase {β : ℝ} (hβ : 0<β) (n : ℤ) :
    let ω := Graph.fermionFrequency (2*π/β) n
    Complex.exp (Complex.I*(ω:ℂ)*(β:ℂ))= -1 := by
  intro ω
  have angle : ω*β=(n:ℝ)*(2*π)+π := by
    dsimp only [ω,Graph.fermionFrequency]
    field_simp
  have a : Complex.I*(ω:ℂ)*(β:ℂ)=(n:ℂ)*(2*(π:ℂ)*Complex.I)+(π:ℂ)*Complex.I := by
    rw [mul_assoc,←Complex.ofReal_mul,angle]
    push_cast
    ring
  rw [a,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]

/-- No equal-energy division is used. Periodicity of the bosonic carrier
is replaced here by the required fermionic minus sign at β. -/
theorem forward_fourier {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (i j : PairFermionMode) (n : ℤ) :
    let ω := Graph.fermionFrequency (2*π/β) n
    (∫ τ in (0:ℝ)..β, Complex.exp (Complex.I*(ω:ℂ)*(τ:ℂ))*forwardTime β d m i j τ)=
      (if i=j then 1 else 0 : ℂ)*hoppingInterval (energy d m i) ω := by
  intro ω
  let E := energy d m i
  let a := -(E:ℂ)+Complex.I*ω
  let δ : ℂ := if i=j then 1 else 0
  let Q : ℂ := 1+(exp (-β*E):ℂ)
  have ep : 0<E := sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (sq_nonneg _))
  have ha : a≠0 := by
    intro e
    have re := congrArg Complex.re e
    simp [a,Complex.mul_re] at re
    exact ep.ne' re
  have qpos : Q≠0 := by
    dsimp only [Q]
    exact_mod_cast (add_pos zero_lt_one (exp_pos (-β*E))).ne'
  have endpt : Complex.exp (a*(β:ℂ))= -(exp (-β*E):ℂ) := by
    rw [show a*(β:ℂ)=(( -β*E:ℝ):ℂ)+Complex.I*(ω:ℂ)*(β:ℂ) by dsimp [a]; push_cast; ring,
      Complex.exp_add,fermion_phase hβ n,←Complex.ofReal_exp,mul_neg_one]
  calc
    _ = ∫ τ in (0:ℝ)..β, (δ/Q)*Complex.exp (a*(τ:ℂ)) := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [Set.uIcc_of_le hβ.le] at hτ
      have hin : 0≤τ ∧ τ≤β := hτ
      dsimp only
      simp only [forwardTime,dif_pos hin,(ordered_rows hβ hd hm hτ.1 hτ.2 i j).1]
      rw [show a*(τ:ℂ)=(( -τ*E:ℝ):ℂ)+Complex.I*ω*(τ:ℂ) by dsimp [a]; push_cast; ring,
        Complex.exp_add,←Complex.ofReal_exp]
      dsimp only [Q,E,δ]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex ha,endpt]
      simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
      change (δ/Q)*((-(exp (-β*E):ℂ)-1)/a)=δ*((E:ℂ)-Complex.I*ω)⁻¹
      rw [show -(exp (-β*E):ℂ)-1= -Q by dsimp [Q]; ring,
        show (E:ℂ)-Complex.I*ω= -a by dsimp [a]; ring]
      field_simp

/-- After the independent heat displacement at each end, the diagonal
Fourier coefficient is exactly the charged propagator in the graph sum. -/
theorem smeared_fourier_line {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (σ : ℝ) (i : PairFermionMode) (n : ℤ) :
    let ω := Graph.fermionFrequency (2*π/β) n
    ((exp (-σ^2*Graph.radius d i.2^2):ℝ):ℂ)^2*
      (∫ τ in (0:ℝ)..β, Complex.exp (Complex.I*(ω:ℂ)*(τ:ℂ))*forwardTime β d m i i τ)=
      Graph.chargedLine (2*π/β) d (2*σ^2) m (n,i.2) := by
  intro ω
  rw [forward_fourier hβ hd hm i i n,if_pos rfl,one_mul]
  unfold Graph.chargedLine Graph.heat
  congr 1
  norm_cast
  rw [sq,←exp_add]
  congr 1
  ring

end UV.ThermalPair.CARTrace
