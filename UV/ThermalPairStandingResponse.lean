import UV.ThermalPairStandingCurrentTwoPoint
import UV.ThermalPairCARPairResponse

/-! Fourier susceptibility of the Hermitian projected free current on the
full finite torus, with the complete spatial, spin and thermal sums. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory UV.SectorPlane CARTrace
open scoped ComplexConjugate

abbrev PairChoice := (Fin 2 × Fin 2) × (OrderedHopWinding × OrderedHopWinding)

def pairChoiceLabel (v : PairChoice) (b : Bool) : SharpCurrentLabel := ((v.1,b),v.2)
def pairParticle (v : PairChoice) : PairFermionMode := (v.1.1.castAdd 2,v.2.1)
def pairAntiparticle (v : PairChoice) : PairFermionMode := (Fin.natAdd 2 v.1.2,v.2.2)

private def labels : PairChoice × Bool ≃ SharpCurrentLabel where
  toFun v := pairChoiceLabel v.1 v.2
  invFun a := ((a.1.1,a.2),a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def standingWeight {d : ℝ} (hd : 0<d) (L κ r : ℝ) (j : MaxwellMode) (v : PairChoice) : ℝ :=
  ‖standingPairVertex hd L κ r j v.1.1 v.1.2 v.2‖^2

def standingKernel {d : ℝ} (hd : 0<d) (β m L κ r : ℝ) (j : MaxwellMode) (v : PairChoice) (τ : ℝ) : ℝ :=
  let K := pairKernel β d m (pairParticle v) (pairAntiparticle v)
  standingWeight hd L κ r j v * (K τ + K (β-τ))

def freePairResponse {d : ℝ} (hd : 0<d) (β m L κ r : ℝ) (j : MaxwellMode) (ν : ℝ) (v : PairChoice) : ℝ :=
  let D := pairGap d m (pairParticle v) (pairAntiparticle v)
  standingWeight hd L κ r j v * pairPopulation β d m (pairParticle v) (pairAntiparticle v) *
    (2*D/(ν^2+D^2))

private theorem grouped {β τ m L κ r : ℝ} (hβ : 0<β) (hL : 0<L) (hm : 0<m)
    (hu : 0<κ*r) (hτ : 0≤τ) (ht : τ<β) (j : MaxwellMode) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let J := projection d (L^3) κ r (position L) direction (standingMode hd L j)
    splitTrace hτ ht.le d m J J = ∑' v,(standingKernel hd β m L κ r j v τ : ℂ) := by
  intro d hd J
  let F (a : SharpCurrentLabel) : ℂ := standingPairTimeTerm hd β m L κ r j a τ
  have eq := standing_current_two_point hβ hL hm hu hτ ht j
  change Summable (fun a => ‖F a‖) ∧ _ = ∑' a,F a at eq
  have sm : Summable (fun v => F (labels v)) := labels.summable_iff.mpr eq.1.of_norm
  rw [eq.2,←labels.tsum_eq F,sm.tsum_prod]
  apply tsum_congr
  intro v
  rw [tsum_fintype,Fintype.sum_bool]
  change ((standingWeight hd L κ r j v * pairKernel β d m (pairParticle v) (pairAntiparticle v) (β-τ) : ℝ):ℂ) +
      ((standingWeight hd L κ r j v * pairKernel β d m (pairParticle v) (pairAntiparticle v) τ : ℝ):ℂ) = _
  rw [←Complex.ofReal_add,standingKernel,mul_add,add_comm]

/-- The equal-time forward vacancy of each species is at least one half.
The already absolutely summable physical trace therefore controls the sum
of all squared standing-wave matrix elements uniformly in carrier time. -/
theorem standing_weight_summable {L κ r : ℝ} (hL : 0<L) (hu : 0<κ*r) (j : MaxwellMode) :
    Summable (standingWeight (d:=2*π/L) (div_pos (by positivity) hL) L κ r j) := by
  let d := 2*π/L
  have hd : 0<d := div_pos (by positivity) hL
  have eq := standing_current_two_point (β:=1) zero_lt_one hL (m:=1) zero_lt_one hu (τ:=0) le_rfl zero_lt_one j
  have inj : Function.Injective (fun v => pairChoiceLabel v false) := by
    intro a b h
    exact congrArg (fun l : SharpCurrentLabel => (l.1.1,l.2)) h
  have S := (eq.1.comp_injective inj).mul_left 4
  apply S.of_nonneg_of_le (fun v => sq_nonneg _) (fun v => ?_)
  let i := pairParticle v
  let k := pairAntiparticle v
  let W := standingWeight hd L κ r j v
  change W ≤ 4 * ‖((W * pairKernel 1 d 1 i k 0 : ℝ):ℂ)‖
  have hW : 0 ≤ W := sq_nonneg _
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hW (pair_kernel_bounds zero_le_one le_rfl 1 d i k).1)]
  have bound (l : PairFermionMode) : 1 + exp (-1*energy d 1 l) ≤ 2 := by
    have E := mass_le_energy zero_le_one d l
    have e := exp_le_one_iff.mpr (show -1*energy d 1 l ≤ 0 by linarith)
    linarith
  have den : (1+exp (-1*energy d 1 i))*(1+exp (-1*energy d 1 k)) ≤ 2*2 :=
    mul_le_mul (bound i) (bound k) (by positivity) (by norm_num)
  have low : 1 ≤ 4 * pairKernel 1 d 1 i k 0 := by
    simp only [pairKernel,neg_zero,zero_mul,exp_zero,mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left low hW]

/-- Physical two-current Gibbs trace evaluated on the carrier interval. -/
def freeCurrentTime (β d m L κ r : ℝ) (hd : 0<d) (j : MaxwellMode) (τ : ℝ) : ℂ :=
  let J := projection d (L^3) κ r (position L) direction (standingMode hd L j)
  if h : 0≤τ ∧ τ≤β then splitTrace h.1 h.2 d m J J else 0

/-- Finite-temperature susceptibility of the actual unit standing mode.
The sum includes both orientations of each pair, over the full lattice. -/
theorem standing_current_fourier {β m L κ r : ℝ} (hβ : 0<β) (hL : 0<L) (hm : 0<m)
    (hu : 0<κ*r) (j : MaxwellMode) (q : ℤ) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let ν := 2*π/β*(q:ℝ)
    let R := freePairResponse hd β m L κ r j ν
    Summable (fun v => ‖(R v : ℂ)‖) ∧
      (∫ τ in (0:ℝ)..β, carrierPhase β q τ * freeCurrentTime β d m L κ r hd j τ) =
        ∑' v,(R v : ℂ) := by
  intro d hd ν R
  let W := standingWeight hd L κ r j
  let F (v : PairChoice) (t : ℝ) := carrierPhase β q t * (standingKernel hd β m L κ r j v t : ℂ)
  have hI (v : PairChoice) : IntegrableOn (F v) (Ioo 0 β) := by
    have continuous : Continuous (F v) := by unfold F carrierPhase standingKernel pairKernel; fun_prop
    exact (continuous.integrableOn_Icc (μ := MeasureTheory.volume)).mono_set Ioo_subset_Icc_self
  have smW : Summable W := standing_weight_summable hL hu j
  have bound (v : PairChoice) : (∫ t in Ioo 0 β, ‖F v t‖) ≤ W v * (2*β) := by
    have cap (t : ℝ) (ht : t ∈ Ioo 0 β) : ‖F v t‖ ≤ W v * 2 := by
      have ph : ‖carrierPhase β q t‖ = 1 := by
        unfold carrierPhase
        rw [Complex.norm_exp]
        simp [Complex.mul_re,Complex.mul_im]
      rw [norm_mul,ph,one_mul,Complex.norm_real]
      let K := pairKernel β d m (pairParticle v) (pairAntiparticle v)
      have h := pair_kernel_bounds hm.le ht.1.le β d (pairParticle v) (pairAntiparticle v)
      have z := pair_kernel_bounds hm.le (sub_nonneg.mpr ht.2.le) β d (pairParticle v) (pairAntiparticle v)
      change ‖W v * (K t + K (β-t))‖ ≤ W v * 2
      have Wpos : 0 ≤ W v := sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg Wpos (add_nonneg h.1 z.1))]
      exact mul_le_mul_of_nonneg_left (by linarith only [h.2,z.2]) Wpos
    have e := setIntegral_mono_on ((hI v).norm) (integrableOn_const (measure_Ioo_lt_top (a:=0) (b:=β)).ne)
      measurableSet_Ioo cap
    simpa only [setIntegral_const,Real.volume_real_Ioo_of_le hβ.le,sub_zero,smul_eq_mul] using
      e.trans_eq (by rw [setIntegral_const,Real.volume_real_Ioo_of_le hβ.le,sub_zero,smul_eq_mul]; ring)
  have sm : Summable (fun v => ∫ t in Ioo 0 β, ‖F v t‖) :=
    (smW.mul_right (2*β)).of_nonneg_of_le (fun v => integral_nonneg (fun _ => norm_nonneg _)) bound
  have coeff (v : PairChoice) : (∫ t in Ioo 0 β, F v t) = (R v : ℂ) := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hβ.le]
    let i := pairParticle v
    let k := pairAntiparticle v
    let K := fun t => (pairKernel β d m i k t : ℂ)
    have row (t : ℝ) : F v t = (W v : ℂ) * (carrierPhase β q t * (K t + K (β-t))) := by
      simp only [F,standingKernel,Complex.ofReal_mul,Complex.ofReal_add,W,K,i,k]
      ring
    simp_rw [row]
    rw [intervalIntegral.integral_const_mul,pair_response_fourier hβ hm]
    change (W v : ℂ) * _ = ((W v * pairPopulation β d m i k * _ : ℝ):ℂ)
    dsimp only [i,k,ν]
    push_cast
    ring
  refine ⟨sm.of_nonneg_of_le (fun v => norm_nonneg _) (fun v => coeff v ▸ norm_integral_le_integral_norm (F v)),?_⟩
  rw [intervalIntegral.integral_of_le hβ.le,integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ t in Ioo 0 β, ∑' v,F v t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [freeCurrentTime,dif_pos (And.intro ht.1.le ht.2.le),grouped hβ hL hm hu ht.1.le ht.2,tsum_mul_left]
    _ = _ := (integral_tsum_of_summable_integral_norm hI sm).symm.trans (tsum_congr coeff)

end UV.ThermalPair.Smeared.Interaction.Cube
