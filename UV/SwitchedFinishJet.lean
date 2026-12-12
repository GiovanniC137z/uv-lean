import UV.SwitchedFinishElectric
import UV.SwitchedFinishSpectral

/-! The circle character on the pair block, its conjugate at closure,
the exact Gaussian contraction, and the normalized connected hopping jet. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ} {ℓ:ℤ}

def noMarks (T:ℝ) : Fin 0→SlabProbe T := Fin.elim0

/-- The intermediate sector is the Fourier shift of the angular vacuum.
The opposite character on closing returns precisely to that vacuum. -/
theorem switched_character (ℓ:ℤ) (θ:UnitAddCircle) :
    fourier ℓ θ * fourier 0 θ = fourier ℓ θ ∧
    star (fourier ℓ θ) * fourier ℓ θ = fourier 0 θ := by
  refine ⟨by simp,?_⟩
  change (starRingEnd ℂ) _ * _ = _
  rw [←fourier_neg,←fourier_add,neg_add_cancel]

def switchedPair (hT:0<T) (d:ℝ) (ℓ:ℤ) (e:ℝ) (A:SlabProbe T) (θ:UnitAddCircle)
    (q:ReturnHistory T) :=
  let z := firstLift q
  let x := q.2.2.1
  let w := lastLift d q
  let a := probeChord (2*π/d) A (projIcc 0 T hT.le q.1.1.1) (firstR q) x z
  let b := probeChord (2*π/d) A (projIcc 0 T hT.le q.1.1.2) (lastR q) (x+z) w
  let c := fourier ℓ θ * Complex.exp (↑(e*a)*Complex.I)
  let l := fourier ℓ θ * star (Complex.exp (↑(e*b)*Complex.I))
  let v := pairHop c (1,0)
  let mid := (switchKill ℓ q:ℂ) * (exp (-(e^2*returnGauss d q)):ℂ) *
    charFun (gaussianReal 0 (2*returnPhoton d q).toNNReal) e
  (pairHop l (v.1,mid*v.2)).1

set_option maxHeartbeats 1100000 in
theorem switched_contraction (hT:0<T) (hd:0<d) (ℓ:ℤ) (e:ℝ) (A:SlabProbe T) (θ:UnitAddCircle)
    (q:ReturnHistory T) :
    switchedPair hT d ℓ e A θ q = switchEntry hT d ℓ 0 (noMarks T) e A q := by
  have hp : 0 ≤ returnPhoton d q := by
    apply div_nonneg _ (by positivity)
    exact tsum_nonneg fun k => (pair_frequency_bound hd _ _ _ _ _ _ _ k).2.1
  have cf : charFun (gaussianReal 0 (2*returnPhoton d q).toNNReal) e =
      (exp (-(e^2*returnPhoton d q)):ℂ) := by
    rw [charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  have mul (a b:ℝ) (h:ℂ) :
      star (fourier ℓ θ * star (Complex.exp (↑(e*b)*Complex.I))) *
        (h*(fourier ℓ θ * Complex.exp (↑(e*a)*Complex.I))) =
      h*Complex.exp (↑(e*(a+b))*Complex.I) := by
    rw [star_mul,star_star,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    have hθ := (switched_character ℓ θ).2
    rw [fourier_zero] at hθ
    nth_rw 2 [←one_mul h]
    rw [←hθ]
    ring
  have val : exp (-(e^2*returnGauss d q))*exp (-(e^2*returnPhoton d q)) =
      exp (-(e^2*returnCost d q)) := by rw [←exp_add];congr 1;unfold returnCost;ring
  dsimp only [switchedPair]
  rw [(pair_contraction _ _ _).2,cf,mul, mul_assoc (switchKill ℓ q:ℂ),←Complex.ofReal_mul,val]
  simp only [switchEntry,pow_zero,switch_mark_prod,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  rfl

def switchVacuum (hT:0<T) (d κ m:ℝ) (ℓ:ℤ) (e:ℝ) :=
  switchResponse hT d κ m ℓ 0 (noMarks T) e

def switchConnected (hT:0<T) (d κ m:ℝ) (ℓ:ℤ) (e:ℝ) (A:SlabProbe T) :=
  switchVacuum hT d κ m ℓ e A-switchVacuum hT d κ m ℓ e 0

/-- Order-two normalized jet with arbitrary regular higher terms. -/
def switchJet (hT:0<T) (d κ m:ℝ) (ℓ:ℤ) (e:ℝ)
    (R:SlabProbe T→ℝ→ℂ) (A:SlabProbe T) (g:ℝ) :=
  1 + (g:ℂ)^2*(switchVacuum hT d κ m ℓ e A + g*R A g)

theorem switched_log (hT:0<T) (d κ m:ℝ) (ℓ:ℤ) (e:ℝ)
    (R:SlabProbe T→ℝ→ℂ) (r:∀ A,ContinuousAt (R A) 0) (A:SlabProbe T) :
    let Z:=switchJet hT d κ m ℓ e R
    Tendsto (fun g:ℝ=>Complex.log (Z A g)/(g:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (switchVacuum hT d κ m ℓ e A)) ∧
    Tendsto (fun g:ℝ=>(Complex.log (Z A g)-Complex.log (Z 0 g))/(g:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (switchConnected hT d κ m ℓ e A)) := by
  intro Z
  have step (P) : Tendsto (fun g:ℝ=>Complex.log (Z P g)/(g:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (switchVacuum hT d κ m ℓ e P)) := by
    let V := switchVacuum hT d κ m ℓ e P
    let S := fun g:ℝ=>V+(g:ℂ)*R P g
    have c : ContinuousAt (Z P) 0 := by
      unfold Z switchJet
      have := r P
      fun_prop
    have z0 : Z P 0=1 := by simp [Z,switchJet]
    have cs : ContinuousAt S 0 := by unfold S; have := r P; fun_prop
    have l : Tendsto S (𝓝[≠] 0) (𝓝 V) := by
      simpa [S] using cs.continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto
    have hd := Complex.hasDerivAt_log Complex.one_mem_slitPlane
    have t : Tendsto (Z P) (𝓝[≠] 0) (𝓝 1) := z0 ▸ c.continuousWithinAt.tendsto
    have u := l.mul ((continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp t)
    rw [dslope_same,hd.deriv,inv_one,mul_one] at u
    apply u.congr'
    filter_upwards [self_mem_nhdsWithin] with g hg
    change g≠0 at hg
    have gn : (g:ℂ)≠0 := by exact_mod_cast hg
    change S g * dslope Complex.log 1 (Z P g) = _
    rw [eq_div_iff (pow_ne_zero 2 gn)]
    have eq := sub_smul_dslope Complex.log 1 (Z P g)
    rw [smul_eq_mul,Complex.log_one,sub_zero,show Z P g-1=(g:ℂ)^2*S g by
      unfold Z switchJet S V; ring] at eq
    exact Eq.trans (by ring) eq
  refine ⟨step A,?_⟩
  simpa only [sub_div,switchConnected] using (step A).sub (step 0)

end UV.ClosedReturn
