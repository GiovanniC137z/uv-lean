import UV.ThermalPairCARPairOrders

/-! The finite-temperature pair transition factor, with its Gibbs occupation
weights. The time integral here uses Lebesgue measure in carrier time. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open Real Set UV.SectorPlane

def pairGap (d m : ℝ) (i j : PairFermionMode) := energy d m i + energy d m j

def pairPopulation (β d m : ℝ) (i j : PairFermionMode) : ℝ :=
  (1 - exp (-β*pairGap d m i j)) /
    ((1 + exp (-β*energy d m i)) * (1 + exp (-β*energy d m j)))

theorem mass_le_energy {m : ℝ} (hm : 0 ≤ m) (d : ℝ) (i : PairFermionMode) : m ≤ energy d m i := by
  change m ≤ sqrt (m^2 + Graph.radius d i.2^2)
  rw [Real.le_sqrt hm (by positivity)]
  linarith only [sq_nonneg (Graph.radius d i.2)]

theorem pair_gap_lower {m : ℝ} (hm : 0 ≤ m) (d : ℝ) (i j : PairFermionMode) :
    2*m ≤ pairGap d m i j := by
  unfold pairGap
  linarith only [mass_le_energy hm d i,mass_le_energy hm d j]

theorem pair_population_bounds {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (d : ℝ) (i j : PairFermionMode) :
    0 < pairPopulation β d m i j ∧ pairPopulation β d m i j ≤ 1 := by
  have gap : 0 < pairGap d m i j := (mul_pos (by norm_num) hm).trans_le (pair_gap_lower hm.le d i j)
  have Z : 1 ≤ (1+exp (-β*energy d m i))*(1+exp (-β*energy d m j)) :=
    one_le_mul_of_one_le_of_one_le (by linarith [exp_pos (-β*energy d m i)]) (by linarith [exp_pos (-β*energy d m j)])
  unfold pairPopulation
  refine ⟨div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) gap))) (by positivity),?_⟩
  apply (div_le_one (by positivity)).mpr
  exact (sub_le_self _ (exp_pos _).le).trans Z

theorem pair_kernel_bounds {τ m : ℝ} (hm : 0 ≤ m) (hτ : 0 ≤ τ) (β d : ℝ) (i j : PairFermionMode) :
    0 ≤ pairKernel β d m i j τ ∧ pairKernel β d m i j τ ≤ 1 := by
  have e : 0 ≤ energy d m i + energy d m j := add_nonneg (hm.trans (mass_le_energy hm d i)) (hm.trans (mass_le_energy hm d j))
  unfold pairKernel
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  apply (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) e)).trans
  exact one_le_mul_of_one_le_of_one_le (by linarith [exp_pos (-β*energy d m i)]) (by linarith [exp_pos (-β*energy d m j)])

theorem pair_kernel_fourier {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (d : ℝ) (i j : PairFermionMode) (q : ℤ) :
    let ν := 2*π/β*(q:ℝ)
    (∫ τ in (0:ℝ)..β, carrierPhase β q τ * (pairKernel β d m i j τ : ℂ)) =
      (pairPopulation β d m i j : ℂ) * hoppingInterval (pairGap d m i j) ν := by
  intro ν
  let D := pairGap d m i j
  let Z : ℂ := ((1 + exp (-β*energy d m i)) * (1 + exp (-β*energy d m j)) : ℝ)
  let c := -(D : ℂ) + Complex.I*(ν : ℂ)
  have pos : 0 < D := (mul_pos (by norm_num) hm).trans_le (pair_gap_lower hm.le d i j)
  have nz : c ≠ 0 := by
    intro h
    have re := congrArg Complex.re h
    simp [c,Complex.mul_re] at re
    exact pos.ne' re
  have row (τ : ℝ) : Complex.exp (c*(τ:ℂ)) =
      (exp (-τ*D):ℂ) * carrierPhase β q τ := by
    rw [show c*(τ:ℂ) = ((-τ*D : ℝ):ℂ) + Complex.I*(ν:ℂ)*(τ:ℂ) by dsimp [c]; push_cast; ring,
      Complex.exp_add,←Complex.ofReal_exp]
    rfl
  have endpt : Complex.exp (c*(β:ℂ)) = (exp (-β*D):ℂ) := by
    rw [row,carrierPhase,PhotonTrace.boson_phase hβ,mul_one]
  calc
    _ = ∫ τ in (0:ℝ)..β, Z⁻¹ * Complex.exp (c*(τ:ℂ)) := by
      apply intervalIntegral.integral_congr
      intro τ _
      dsimp only
      rw [row]
      change _ * ((exp (-τ*D) / _ : ℝ) : ℂ) = _
      rw [Complex.ofReal_div]
      change _ * ((exp (-τ*D):ℂ) / Z) = _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex nz,endpt]
      simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
      have inv : hoppingInterval D ν = -c⁻¹ := by
        change ((D:ℂ)-Complex.I*(ν:ℂ))⁻¹ = _
        rw [show (D:ℂ)-Complex.I*(ν:ℂ) = -c by dsimp [c]; ring,inv_neg]
      change _ = (pairPopulation β d m i j : ℂ) * hoppingInterval D ν
      rw [inv,pairPopulation,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
      change Z⁻¹ * (((exp (-β*D):ℂ)-1)/c) = (1-(exp (-β*D):ℂ))/Z * -c⁻¹
      ring

/-- Both thermal orientations combine to a positive real spectral weight
at every signed integer carrier, including the static frequency. -/
theorem pair_response_fourier {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (d : ℝ)
    (i j : PairFermionMode) (q : ℤ) :
    let ν := 2*π/β*(q:ℝ)
    let D := pairGap d m i j
    let K := fun τ => (pairKernel β d m i j τ : ℂ)
    (∫ τ in (0:ℝ)..β, carrierPhase β q τ * (K τ + K (β-τ))) =
      ((pairPopulation β d m i j * (2*D/(ν^2 + D^2)) : ℝ) : ℂ) := by
  intro ν D K
  have pos : 0 < D := (mul_pos (by norm_num) hm).trans_le (pair_gap_lower hm.le d i j)
  have cont : Continuous K := by unfold K pairKernel; fun_prop
  have cp : Continuous (carrierPhase β q) := by unfold carrierPhase; fun_prop
  simp_rw [mul_add]
  have reverseCont : Continuous (fun τ : ℝ => K (β-τ)) := cont.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (cp.mul cont |>.intervalIntegrable ..)
      (cp.mul reverseCont |>.intervalIntegrable ..),
    reflected_integral hβ,pair_kernel_fourier hβ hm,pair_kernel_fourier hβ hm]
  have flip : 2*π/β*((-q:ℤ):ℝ) = -ν := by dsimp only [ν]; push_cast; ring
  rw [flip,←mul_add,Complex.ofReal_mul]
  congr 1
  change ((D:ℂ)-Complex.I*(ν:ℂ))⁻¹ + ((D:ℂ)-Complex.I*((-ν:ℝ):ℂ))⁻¹ =
    ((2*D/(ν^2+D^2) : ℝ) : ℂ)
  let a := (D:ℂ)-Complex.I*(ν:ℂ)
  let b := (D:ℂ)+Complex.I*(ν:ℂ)
  have nonzero (s : ℝ) : (D:ℂ)-Complex.I*(s:ℂ) ≠ 0 := by
    intro h
    have re := congrArg Complex.re h
    simp [Complex.mul_re] at re
    exact pos.ne' re
  have prod : a*b = ((ν^2+D^2 : ℝ):ℂ) := by
    dsimp [a,b]
    push_cast
    linear_combination -(ν:ℂ)^2 * Complex.I_sq
  have B : ((D:ℂ)-Complex.I*((-ν:ℝ):ℂ)) = b := by dsimp [b]; push_cast; ring
  rw [B,Complex.ofReal_div,←prod]
  change a⁻¹ + b⁻¹ = ((2*D : ℝ):ℂ)/(a*b)
  have hb : b ≠ 0 := B ▸ nonzero (-ν)
  field_simp [show a ≠ 0 from nonzero ν,hb]
  dsimp [a,b]
  push_cast
  ring

end UV.ThermalPair.CARTrace
