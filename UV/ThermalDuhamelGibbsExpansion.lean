import UV.ThermalDuhamelIntegralTrace
import UV.ThermalDuhamelOccupationBounds

/-! Finite coupling expansion of the full Gibbs trace for the realized
occupation Hamiltonian. The fixed interaction supplies the same free
insertion in all coefficients and in the interacting remainder. -/

noncomputable section
namespace UV.ThermalPair.Smeared
open Real Set MeasureTheory Duhamel
open scoped ComplexInnerProductSpace

variable {d m β : ℝ} {V W : Interaction.domain d →ₗ[ℂ] MatterOccupation}

theorem occupation_heat_trace (S : OccupationDynamics d m β V) {ι : Type*}
    (a : HilbertBasis ι ℂ MatterOccupation) {t : ℝ} (ht : 0≤t)
    (sm : Summable (fun i => exp (-t*S.energy i))) :
    diagonalTrace a (occupationHeat S t) = ∑' i, (exp (-t*S.energy i):ℂ) := by
  have ev := spectralHeat_eigen S.basis S.energy S.cost_nonnegative S.energy_lower ht
  have heat := heat_nuclear S.basis (occupationHeat S t) S.energy t ev sm
  rw [heat.diagonalTrace_eq a S.basis]
  apply tsum_congr
  intro i
  rw [occupationHeat,ev i,inner_smul_right,inner_self_eq_norm_sq_to_K,
    S.basis.orthonormal.norm_eq_one]
  simp

set_option maxHeartbeats 650000 in
/-- The exact trace polynomial through order N-1 has free, time-ordered
coefficients. The coupling interval is fixed before the remainder bound
is chosen. All eigenbases are complete, with the full mode sums. -/
theorem occupation_gibbs_expansion (T : OccupationDynamics d m β
      (0 : Interaction.domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β) {C G : ℝ} (hC : 0≤C) (hG : 0≤G)
    (bound : ∀ x, ‖W x‖≤C*Interaction.graphSize d (x:MatterOccupation)) :
    ∃ K : Op MatterOccupation,
      ‖K‖≤sqrt 2*C ∧
      (∀ j, K (T.basis j)=((sqrt (1+(T.energy j+T.cost)))⁻¹:ℝ) •
        W ⟨T.basis j,T.photon (T.eigen j).choose⟩) ∧
      let Q := fun s => K.comp (occupationGraphHeat T s)
      let a := fun n => ∫ u in simplex n β, diagonalTrace T.basis (insertionWord Q (occupationHeat T) β u)
      ∀ N, ∃ M : ℝ, 0≤M ∧
        ∀ (g : ℝ), |g|≤G → ∀ S : OccupationDynamics d m β ((g:ℂ) • W),
          ∃ R : ℂ,
            R = (-(g:ℂ))^N*(∫ u in simplex N β, diagonalTrace T.basis (insertionWord Q (occupationHeat S) β u)) ∧
            (∑' i, (exp (-β*S.energy i):ℂ)) = (∑ n ∈ Finset.range N, (-(g:ℂ))^n*a n)+R ∧
            ‖R‖ ≤ |g|^N*M := by
  obtain ⟨K,hK,cols,step⟩ := occupation_linear_duhamel T hC bound
  refine ⟨K,hK,cols,?_⟩
  intro Q a
  classical
  letI : Countable T.index := T.countable
  letI : Nontrivial MatterOccupation := by
    let z : JointOccupation := (∅,0)
    refine ⟨⟨lp.single 2 z 1,0,?_⟩⟩
    intro h
    have e := congrArg (fun f : MatterOccupation => f z) h
    simp only [lp.single_apply,Pi.single_eq_same,lp.coeFn_zero,Pi.zero_apply,one_ne_zero] at e
  let B := (1+(G*C)^2)/2
  let P := exp (β*B)+‖K‖*exp (β*T.cost)
  have hB : 0≤B := by dsimp [B]; positivity
  have hP : 0≤P := by dsimp [P]; positivity
  have qcont : ContinuousOn Q (Ioi 0) := continuousOn_const.clm_comp
    (fun s hs => (graphSpectralHeat_continuousAt T.basis T.energy
      T.cost_nonnegative T.energy_lower hs).continuousWithinAt)
  have qnorm (s : ℝ) (hs : 0<s) (hu : s≤β) : ‖Q s‖≤P*(1+(sqrt s)⁻¹) := by
    change ‖K.comp (occupationGraphHeat T s)‖≤_
    apply (K.opNorm_comp_le _).trans
    have h := graphSpectralHeat_norm T.basis T.energy T.cost_nonnegative T.energy_lower hs hu
    apply (mul_le_mul_of_nonneg_left h (norm_nonneg K)).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (exp_pos _).le) (by positivity)
  have zeroBound (x : Interaction.domain d) :
      ‖(0 : Interaction.domain d →ₗ[ℂ] MatterOccupation) x‖≤(G*C)*Interaction.graphSize d (x:MatterOccupation) := by
    simp only [LinearMap.zero_apply,norm_zero]
    unfold Interaction.graphSize
    positivity
  have scaledBound (g : ℝ) (hg : |g|≤G) (x : Interaction.domain d) :
      ‖((g:ℂ) • W) x‖≤(G*C)*Interaction.graphSize d (x:MatterOccupation) := by
    rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (a := |g|) hg (bound x) (norm_nonneg _) hG).trans_eq (by ring)
  obtain ⟨eT,trT⟩ := T.gibbs_of_graph_bound zeroBound hd hm
  have heatnorm {V' : Interaction.domain d →ₗ[ℂ] MatterOccupation}
      (U : OccupationDynamics d m β V') (eU : ∀ i, 0≤U.energy i+B)
      (s : ℝ) (hs : 0<s) (hu : s≤β) : ‖occupationHeat U s‖≤P :=
    (spectralHeat_norm U.basis U.energy hB eU hs.le hu).trans (le_add_of_nonneg_right (by positivity))
  have integrable {V' : Interaction.domain d →ₗ[ℂ] MatterOccupation}
      (U : OccupationDynamics d m β V') (eU : ∀ i, 0≤U.energy i+B) (n : ℕ) :
      IntegrableOn (insertionWord Q (occupationHeat U) β) (simplex n β) := by
    have hU : ContinuousOn (occupationHeat U) (Ioi 0) :=
      fun s hs => (spectralHeat_continuousAt U.basis U.energy hB eU hs).continuousWithinAt
    exact insertionWord_integrable hβ hP qcont hU qnorm (heatnorm U eU) n
  let Z (n : ℕ) := exp (reserve n β*B)*(∑' z, exp (-(reserve n β/2)*freeEnergy d m z))
  have zpos (n : ℕ) : 0≤Z n := by
    exact mul_nonneg (exp_pos _).le (tsum_nonneg (fun _ => (exp_pos _).le))
  have coeff {V' : Interaction.domain d →ₗ[ℂ] MatterOccupation}
      (U : OccupationDynamics d m β V') (eU : ∀ i, 0≤U.energy i+B)
      (trU : ∀ τ : ℝ, 0<τ → Summable (fun i => exp (-τ*U.energy i)) ∧
        (∑' i, exp (-τ*U.energy i)) ≤ exp (τ*B)*(∑' z, exp (-(τ/2)*freeEnergy d m z)))
      (n : ℕ) :
      Summable (fun i => ‖⟪T.basis i,insertionCoefficient Q (occupationHeat U) n β (T.basis i)⟫‖) ∧
      diagonalTrace T.basis (insertionCoefficient Q (occupationHeat U) n β) =
        (∫ u in simplex n β, diagonalTrace T.basis (insertionWord Q (occupationHeat U) β u)) ∧
      ‖diagonalTrace T.basis (insertionCoefficient Q (occupationHeat U) n β)‖ ≤
        remainderConstant n β P (Z n) := by
    let τ := reserve n β
    have ht : 0<τ := by dsimp [τ,reserve]; positivity
    have un := (heat_nuclear U.basis (occupationHeat U τ) U.energy τ
      (spectralHeat_eigen U.basis U.energy hB eU ht.le) (trU τ ht).1).mono (trU τ ht).2
    have tn := (heat_nuclear T.basis (occupationHeat T τ) T.energy τ
      (spectralHeat_eigen T.basis T.energy hB eT ht.le) (trT τ ht).1).mono (trT τ ht).2
    have cutU (s : ℝ) (hs : 0<s) (_hu : s+τ≤β) :
        NuclearCost U.index (occupationHeat U (s+τ)) (Z n*‖occupationHeat U s‖) := by
      have split : occupationHeat U (s+τ) = occupationHeat U s*occupationHeat U τ :=
        spectralHeat_add U.basis U.energy hB eU hs.le ht.le
      rw [split]
      simpa only [mul_one,norm_one,mul_comm (Z n)] using un.sandwich (occupationHeat U s) 1
    have cutQ (s : ℝ) (hs : 0<s) (_hu : s+τ≤β) :
        NuclearCost T.index (Q (s+τ)) (Z n*‖Q s‖) := by
      have split : Q (s+τ) = Q s*occupationHeat T τ := by
        change K.comp (graphSpectralHeat T.basis T.energy T.cost (s+τ)) =
          (K.comp (graphSpectralHeat T.basis T.energy T.cost s))*occupationHeat T τ
        rw [graphSpectralHeat_add T.basis T.energy T.cost_nonnegative T.energy_lower hs ht.le]
        rfl
      rw [split]
      simpa only [mul_one,norm_one,mul_comm (Z n)] using tn.sandwich (Q s) 1
    refine insertionCoefficient_trace T.basis hβ (integrable U eU n) (fun t h => ?_)
    obtain ⟨J,hJ⟩ := insertionWord_nuclear hβ hP (zpos n) qnorm (heatnorm U eU) cutQ cutU h
    exact hJ.diagonal T.basis
  intro N
  let M := remainderConstant N β P (Z N)
  have hM : 0≤M := by
    unfold M remainderConstant short
    exact mul_nonneg (mul_nonneg (zpos N) (pow_nonneg hP _)) (integral_nonneg (fun _ => by positivity))
  refine ⟨M,hM,?_⟩
  intro g hg S
  obtain ⟨eS,trS⟩ := S.gibbs_of_graph_bound (scaledBound g hg) hd hm
  have op := insertion_expansion (g := (g:ℂ)) hβ (integrable T eT) (integrable S eS)
    (fun t ht _ => step g S t ht) N
  have expTrace := insertion_expansion_trace T.basis op
    (fun n _ => (coeff T eT trT n).1.of_norm) (coeff S eS trS N).1.of_norm
  have eqGibbs := occupation_heat_trace S T.basis hβ.le (trS β hβ).1
  let R := (-(g:ℂ))^N*diagonalTrace T.basis (insertionCoefficient Q (occupationHeat S) N β)
  refine ⟨R,by dsimp only [R]; rw [(coeff S eS trS N).2.1],?_,?_⟩
  · rw [←eqGibbs,expTrace]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [(coeff T eT trT n).2.1]
  · dsimp only [R]
    rw [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (coeff S eS trS N).2.2 (pow_nonneg (abs_nonneg _) _)

end UV.ThermalPair.Smeared
