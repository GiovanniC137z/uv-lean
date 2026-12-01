import UV.HeatLinkSoftNovResolvent

/-! All momentum derivatives of the mass-normalized regular free resolvent.
The normalized inverse is the mass-one Dirac inverse on a fixed compact
ball after the Gaussian momentum has been rescaled by the inverse mass. -/
noncomputable section
namespace UV.HeatLinkMarks
open Real Metric Set
open scoped Matrix.Norms.L2Operator SchwartzMap ContDiff

private def heatWidth {σ : ℝ} (hσ : 0<σ) : OSFourSpace ≃L[ℝ] OSFourSpace :=
  (LinearEquiv.smulOfUnit (M:=OSFourSpace) (Units.mk0 σ hσ.ne')).toContinuousLinearEquiv

private def dampedMomentum {σ : ℝ} (hσ : 0<σ) : 𝓢(OSFourSpace,OSFourSpace) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.id ℝ OSFourSpace).hasTemperateGrowth
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (heatWidth hσ) UV.GaussianSymbol.gaussian)

private theorem dampedMomentum_apply {σ : ℝ} (hσ : 0<σ) (k : OSFourSpace) :
    dampedMomentum hσ k = exp (-(σ^2*‖k‖^2)) • k := by
  change exp (-‖σ • k‖^2) • k = _
  rw [norm_smul,Real.norm_of_nonneg hσ.le,mul_pow]

private def dampedMatrix {σ : ℝ} (hσ : 0<σ) : 𝓢(OSFourSpace,DiracMatrix) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) compressedCliffordVertex.hasTemperateGrowth
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (heatWidth hσ) UV.GaussianSymbol.gaussian)

private theorem dampedMatrix_apply {σ : ℝ} (hσ : 0<σ) (k : OSFourSpace) :
    dampedMatrix hσ k = kinetic σ k := by
  change exp (-‖σ • k‖^2) • compressedCliffordVertex k = _
  rw [kinetic,norm_smul,Real.norm_of_nonneg hσ.le,mul_pow]

private theorem unitPropagator_smooth : ContDiff ℝ ∞ (freeDiracPropagator 1) := by
  have hm : ContDiff ℝ ∞ (fun k : OSFourSpace => ((‖k‖^2 + (1:ℝ)^2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).add contDiff_const)
  have hn : ContDiff ℝ ∞ (fun k : OSFourSpace => -compressedCliffordVertex k + (1:DiracMatrix)) :=
    compressedCliffordVertex.contDiff.neg.add contDiff_const
  have he (k : OSFourSpace) : freeDiracNumerator 1 k = -compressedCliffordVertex k + (1:DiracMatrix) := by
    simp [freeDiracNumerator,compressedCliffordVertex,neg_smul]
  unfold freeDiracPropagator
  simp_rw [he]
  exact (isBoundedBilinearMap_smul (𝕜:=ℝ) (𝕜':=ℂ) (E:=DiracMatrix)).contDiff.comp
    ((hm.inv (fun k => by exact_mod_cast (by positivity : (‖k‖^2+(1:ℝ)^2)≠0))).prodMk hn)

private theorem unitPropagator_scale {v : ℝ} (hv : 0<v) (q : OSFourSpace) :
    freeDiracPropagator 1 (v⁻¹ • q) = (v:ℂ) • freeDiracPropagator v q := by
  have hv' : (v:ℂ)≠0 := by exact_mod_cast hv.ne'
  have hsym : freeDiracSymbol 1 (v⁻¹ • q) = (v:ℂ)⁻¹ • freeDiracSymbol v q := by
    simp only [freeDiracSymbol,diracSlash_real_smul,Complex.ofReal_inv,Complex.ofReal_one,one_smul,
      smul_add,smul_smul,inv_mul_cancel₀ hv',mul_comm Complex.I]
  have hD : freeDiracSymbol 1 (v⁻¹ • q) * ((v:ℂ) • freeDiracPropagator v q) = 1 := by
    rw [hsym,smul_mul_smul,inv_mul_cancel₀ hv',one_smul,freeDiracSymbol_mul_propagator hv]
  calc
    _ = freeDiracPropagator 1 (v⁻¹ • q) * 1 := (mul_one _).symm
    _ = _ := by rw [←hD,←mul_assoc,freeDiracPropagator_mul_symbol (by norm_num : (0:ℝ)<1),one_mul]

/-- Composition of a smooth map with a bounded Schwartz map scaled by
any inverse mass in (0,1/m]. All derivatives through the requested
order are uniformly bounded. -/
private theorem scaled_composition_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : OSFourSpace → Y) (hg : ContDiff ℝ ∞ g) (f : 𝓢(OSFourSpace,OSFourSpace))
    {m : ℝ} (hm : 0<m) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ i≤n, ∀ v : ℝ, m≤v → ∀ k : OSFourSpace,
      ‖iteratedFDeriv ℝ i (fun k => g (v⁻¹ • f k)) k‖ ≤ C := by
  let B := (Finset.Iic (0,n)).sup (fun j : ℕ × ℕ => SchwartzMap.seminorm ℝ j.1 j.2) f
  have hB (i : ℕ) (hi : i≤n) (k : OSFourSpace) : ‖iteratedFDeriv ℝ i f k‖ ≤ B := by
    simpa only [pow_zero,one_mul] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜:=ℝ) (m:=(0,n)) (k:=0) le_rfl hi f k
  have hB0 : 0≤B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  let D := max 1 (m⁻¹*B)
  let K := closedBall (0:OSFourSpace) D
  have hD : 1≤D := le_max_left ..
  have hK : IsCompact K := isCompact_closedBall ..
  have smooth (i : ℕ) : Continuous (iteratedFDeriv ℝ i g) :=
    ((hg.of_le (show (i:WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top))).continuous_iteratedFDeriv'
  choose M HM using fun i : Fin (n+1) => hK.exists_bound_of_continuousOn (smooth i).continuousOn
  let U := ∑ i,max (M i) 0
  have hU (i : Fin (n+1)) : M i≤U := (le_max_left ..).trans
    (Finset.single_le_sum (f:=fun j => max (M j) 0) (fun j _ => le_max_right ..) (Finset.mem_univ i))
  let A := fun i : Fin (n+1) => (i.val.factorial:ℝ)*U*D^i.val
  have ha (i) : 0≤A i := mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => le_max_right ..)) (pow_nonneg (zero_le_one.trans hD) _)
  refine ⟨∑ i,A i,Finset.sum_nonneg fun j _ => ha j,?_⟩
  intro i hi v hv k
  have hvp := hm.trans_le hv
  let q := fun x : OSFourSpace => v⁻¹ • f x
  have hq (j : ℕ) (hj : j≤n) : ‖iteratedFDeriv ℝ j q k‖ ≤ D := by
    dsimp only [q]
    rw [iteratedFDeriv_const_smul_apply' (f.smooth j).contDiffAt,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hvp.le)]
    exact (mul_le_mul (inv_anti₀ hm hv) (hB j hj k) (norm_nonneg _) (inv_nonneg.mpr hm.le)).trans (le_max_right ..)
  have hk : q k ∈ K := by simpa only [K,mem_closedBall_zero_iff,norm_iteratedFDeriv_zero] using hq 0 (Nat.zero_le _)
  have H := norm_iteratedFDeriv_comp_le (N:=∞) (n:=i) hg ((f.smooth ⊤).const_smul v⁻¹)
    (by exact_mod_cast le_top) k (C:=U) (D:=D)
    (fun j hj => (HM ⟨j,by omega⟩ (q k) hk).trans (hU _))
    (fun j hpos hj => (hq j (hj.trans hi)).trans (le_self_pow₀ hD (by omega)))
  exact H.trans (Finset.single_le_sum (f:=A) (fun j _ => ha j) (Finset.mem_univ ⟨i,by omega⟩))

private theorem normalized_factor {σ v : ℝ} (hσ : 0<σ) (hv : 0<v) (p : OSFourSpace) :
    (v:ℂ)^2 • resolventRemainder v σ p =
      -freeDiracPropagator 1 (v⁻¹ • dampedMomentum hσ p)*dampedMatrix hσ p := by
  have hv' : (v:ℂ)≠0 := by exact_mod_cast hv.ne'
  have hR : propagator v σ p = freeDiracPropagator v (dampedMomentum hσ p) := by
    simpa only [dampedMomentum_apply,propagator,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using
      (locked_free_inverse hv σ (UV.HeatMaxwell.heatSectorCoordinates.symm p)).1
  simp only [unitPropagator_scale hv,←hR,dampedMatrix_apply,free_heat_resolvent_split hv,
    pow_two,neg_smul,neg_mul,Algebra.smul_mul_assoc]
  rw [smul_neg,smul_smul,mul_assoc,mul_inv_cancel₀ hv',mul_one]

/-- All Schwartz seminorms of the actual normalized remainder multiplier
are uniformly bounded as the auxiliary mass ranges over [m,∞). -/
theorem free_heat_resolvent_all_seminorms {σ m : ℝ} (hσ : 0<σ) (hm : 0<m) (N n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v : ℝ, m≤v → ∀ k : OSFourSpace,
      (1+‖k‖)^N*‖iteratedFDeriv ℝ n (fun p => (v:ℂ)^2 • resolventRemainder v σ p) k‖ ≤ C := by
  let g := fun p : OSFourSpace => -freeDiracPropagator 1 p
  let f := dampedMomentum hσ
  let T := dampedMatrix hσ
  obtain ⟨U,hU,hu⟩ := scaled_composition_bound g unitPropagator_smooth.neg f hm n
  let B := 2^N * (Finset.Iic (N,n)).sup (fun j : ℕ × ℕ => SchwartzMap.seminorm ℝ j.1 j.2) T
  have hB (i : ℕ) (hi : i≤n) (k : OSFourSpace) : (1+‖k‖)^N*‖iteratedFDeriv ℝ i T k‖ ≤ B :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(N,n)) le_rfl hi T k
  have b0 : 0≤B := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hB 0 (Nat.zero_le _) 0)
  refine ⟨∑ i∈Finset.range (n+1), (n.choose i:ℝ)*U*B,Finset.sum_nonneg (fun i _ => by positivity),?_⟩
  intro v hv k
  have hvp := hm.trans_le hv
  let G := fun p : OSFourSpace => g (v⁻¹ • f p)
  have he (p : OSFourSpace) : (v:ℂ)^2 • resolventRemainder v σ p = G p*T p := normalized_factor hσ hvp p
  simp_rw [he]
  have hG : ContDiff ℝ ∞ G := unitPropagator_smooth.neg.comp ((f.smooth ⊤).const_smul v⁻¹)
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hG (T.smooth ⊤) k (by exact_mod_cast le_top)) (by positivity)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i≤n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
  have h := mul_le_mul (hu i hin v hv k) (hB (n-i) (Nat.sub_le n i) k)
    (mul_nonneg (by positivity) (norm_nonneg _)) hU
  change (1+‖k‖)^N*((n.choose i:ℝ)*‖iteratedFDeriv ℝ i G k‖*‖iteratedFDeriv ℝ (n-i) T k‖) ≤ _
  calc
    _ = (n.choose i:ℝ)*(‖iteratedFDeriv ℝ i G k‖*((1+‖k‖)^N*‖iteratedFDeriv ℝ (n-i) T k‖)) := by ring
    _ ≤ (n.choose i:ℝ)*(U*B) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The regular multiplier as a matrix-valued Schwartz function, normalized
by the square of its positive mass. -/
def normalizedHeatMultiplier {σ v : ℝ} (hσ : 0<σ) (hv : 0<v) : 𝓢(OSFourSpace,DiracMatrix) where
  toFun p := (v:ℂ)^2 • resolventRemainder v σ p
  smooth' := by
    simp_rw [normalized_factor hσ hv]
    exact (unitPropagator_smooth.neg.comp (((dampedMomentum hσ).smooth ⊤).const_smul v⁻¹)).mul
      ((dampedMatrix hσ).smooth ⊤)
  decay' N n := by
    obtain ⟨C,_,h⟩ := free_heat_resolvent_all_seminorms hσ hv N n
    exact ⟨C,fun p => (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg p) (by linarith : ‖p‖ ≤ 1+‖p‖) N) (norm_nonneg _)).trans (h v le_rfl p)⟩

end UV.HeatLinkMarks
