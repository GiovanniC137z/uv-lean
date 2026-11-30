import UV.ThermalPairProjectedRealization
import UV.ThermalPairInteractionStanding
import UV.ThermalPairRealizedSpectrum
import UV.ThermalPairWeakSpread
import UV.ThermalPairCurrentWitness

/-! Positive thermal photon weight for the actual finite cubic torus
standing-wave Hamiltonian, including its complete interacting basis. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory UV.SectorPlane
open scoped ComplexInnerProductSpace

private theorem basis_nonempty {ι : Type*} (b : HilbertBasis ι ℂ MatterOccupation) : Nonempty ι := by
  classical
  by_contra h
  letI : IsEmpty ι := not_nonempty_iff.mp h
  let z : JointOccupation := (∅,0)
  let w : MatterOccupation := lp.single 2 z 1
  have hw : b.repr w=b.repr 0 := by ext i; exact isEmptyElim i
  have hzero : w=0 := b.repr.injective hw
  have e := congrArg (fun f : MatterOccupation => f z) hzero
  simp only [w,lp.single_apply,Pi.single_eq_same,lp.coeFn_zero,Pi.zero_apply,one_ne_zero] at e

/-- Each real unit transverse standing wave of the actual cubic model
has the full positive finite-temperature spectrum with both contact
sum rules and the same-current transition identity. -/
theorem cube_standing_thermal_spectrum {L m κ r β : ℝ} (hL : 0<L) (hm : 0<m)
    (hκ : 0<κ) (hr : 0<r) (hβ : 0<β) (g : ℝ) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let v := standingMode hd L
    let J := fun i => projection d (L^3) κ r (position L) direction (v i)
    let W := projectedInteraction (V := L^3) hd (pow_pos hL 3) hκ hr g (position L) direction v (standing_modes_orthonormal hd hL)
    ∃ (a : ℝ) (ha : 0<a) (R : EndOp) (hR : Function.Injective R),
      let H := thermalShiftedInverse R hR a
      IsSelfAdjoint H ∧ IsCompactOperator R ∧
      (∀ x : MatterOccupation, ∃ hx : physicalFreeResolvent d m ha x ∈ H.domain,
        H ⟨physicalFreeResolvent d m ha x,hx⟩ =
          x-(a:ℂ) • physicalFreeResolvent d m ha x+W (freeResolventToPhotonDomain d m ha x)) ∧
      ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ MatterOccupation) (E : ι → ℝ)
        (u : ι → MatterOccupation),
        Summable (fun j => exp (-(β/2)*E j)) ∧
        (∀ j, physicalFreeResolvent d m ha (u j)=b j) ∧
        (∀ j, ∃ hj : b j ∈ H.domain, H ⟨b j,hj⟩=(E j:ℂ) • b j) ∧
        ∀ i : MaxwellMode,
          let A := fun j => formPosition hd i (freeResolventToPhotonDomain d m ha (u j))
          let k := photonFrequency d i
          let c := g*k*exp (-r*k)
          let Z := ∑' j,exp (-β*E j)
          let ρ := gibbsSpectrum β Z E (fun j l => ⟪b j,A l⟫)
          let η := gibbsSpectrum β Z E (fun j l => ⟪b j,J i (b l)⟫)
          (ρ.withDensity (fun s => ENNReal.ofReal ((s-k^2)^2)) = ENNReal.ofReal (c^2) • η) ∧
          ρ univ=1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ)=k^2 ∧
          (∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2))) ∧
          (∀ (n : ℤ), n≠0 → ∀ dA dJ : ℝ,
            let C₀ := (((2*π/β)*(n:ℝ))^2+k^2)⁻¹
            connectedThermalCoefficient β Z E (fun j l => ⟪b j,A l⟫) dA n =
              C₀+c^2*C₀^2*connectedThermalCoefficient β Z E
                (fun j l => ⟪b j,J i (b l)⟫) dJ n) ∧
          (g≠0 → 0<ρ (Ioo 0 (k^2)) ∧ 0<ρ (Ioi (k^2)) ∧
            ∀ x : ℝ, 0<x → (x+k^2)⁻¹ < energyResolvent ρ x) := by
  intro d hd v J W
  let V := L^3
  have hV : 0<V := pow_pos hL 3
  let M := projectedInteractionBound (μ := measure L) d V κ r
  have M0 : 0≤M := projectedInteractionBound_nonnegative d V κ r
  have norm (j : MaxwellMode) : ‖J j‖≤M :=
    projection_norm hd hV (mul_pos hκ hr) _ ((standing_modes_orthonormal hd hL).norm_eq_one j)
  have fib (j : MaxwellMode) : Fiber (J j) ∧ Fiber (star (J j)) :=
    projection_fibers hd hV (mul_pos hκ hr) (position_measurable L) direction_measurable (v j)
  obtain ⟨a,ha,R,hR,a1,hself,hcompact,dom,action,_,⟨cost,_,form⟩,base⟩ :=
    projected_occupation_hamiltonian hd hm hV hκ hr g (position L) direction
      (position_measurable L) direction_measurable v (standing_modes_orthonormal hd hL)
  let H := thermalShiftedInverse R hR a
  obtain ⟨ι,count,b,E,eig,half⟩ := base β hβ
  have range (j : ι) : b j ∈ LinearMap.range (physicalFreeResolvent d m ha).toLinearMap := by
    apply (shiftedDiagonal_range _ _ ha _).mpr
    have hb := (dom (b j)).mp (eig j).choose
    have hs := (lp.memℓp (b j)).const_smul (a:ℂ)
    convert hs.add hb using 1
    funext z
    simp [Complex.ofReal_add]
    ring
  choose u bu using range
  have same (j : ι) : (physicalFreeResolvent d m ha (u j))=b j := bu j
  have e (j : ι) : u j-(a:ℂ) • physicalFreeResolvent d m ha (u j) +
      operator hd hr g J M0 norm (freeResolventToPhotonDomain d m ha (u j))=(E j:ℂ) • b j := by
    obtain ⟨hx,act⟩ := action (u j)
    have ej := (eig j).choose_spec
    rw [show (⟨b j,(eig j).choose⟩ : H.domain) = ⟨_,hx⟩ from Subtype.ext (same j).symm,act] at ej
    exact ej
  have low (j : ι) : (∑' z,physicalFreeEnergy d m z*‖b j z‖^2)/2-cost≤E j := by
    have f := (form ⟨b j,(eig j).choose⟩).2
    rw [(eig j).choose_spec,inner_smul_right] at f
    have h1 := b.orthonormal.norm_eq_one j
    have uu : ⟪b j,b j⟫=(1:ℂ) := by classical simp [orthonormal_iff_ite.mp b.orthonormal]
    simpa only [h1,one_pow,mul_one,uu,Complex.ofReal_re] using f
  letI := basis_nonempty b
  refine ⟨a,ha,R,hR,hself,hcompact,action,ι,count,b,E,u,half,same,eig,?_⟩
  intro i
  have res := realized_photon_weight hd ha a1 hr hβ g J M0 norm fib i
    (show IsSelfAdjoint (J i) from projected_real_selfadjoint (position L) direction (v i)
      (standing_mode_real hd L i))
    b E u same e cost low half
  refine ⟨res.1,res.2.1,res.2.2.1,res.2.2.2.1,res.2.2.2.2.1,res.2.2.2.2.2,?_⟩
  intro hg
  let k := photonFrequency d i
  let c := g*k*exp (-r*k)
  have hk : 0<k := photonFrequency_pos hd i
  have hc : c≠0 := mul_ne_zero (mul_ne_zero hg hk.ne') (exp_pos _).ne'
  have Zs : Summable (fun j => exp (-β*E j)) := by
    apply (half.mul_left (∑' j, exp (-(β/2)*E j))).of_nonneg_of_le (fun _ => (exp_pos _).le)
    intro j
    rw [show -β*E j=(-(β/2)*E j)+(-(β/2)*E j) by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (half.le_tsum j (fun l _ => (exp_pos _).le)) (exp_pos _).le
  have hZ := Zs.tsum_pos (fun _ => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _)
  obtain ⟨ij,entry⟩ := standing_upward_witness hL hm hκ hr ha g H.domain H.toFun
    (closing_symmetric_of_selfAdjoint H hself) b E eig i action
  exact spread_from_measure hβ hZ hc E _ (fun j l => ⟪b j,J i (b l)⟫) ij entry
    res.2.1 res.2.2.1 res.2.2.2.1 res.1

end UV.ThermalPair.Smeared.Interaction.Cube
