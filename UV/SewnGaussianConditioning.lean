import UV.SewnGaussianScores

/-! The affine conditional law of a normal block at an independent system
of linear seam equations.  The joint-measure identity specifies the
version of conditioning even when a single seam fiber has zero measure. -/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder ENNReal

namespace UV.SewnGaussianScores

variable {n r s : ℕ}

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Mat (r n : ℕ) := Matrix (Fin r) (Fin n) ℝ

private theorem meas_mulVec (A : Mat r n) : Measurable (A *ᵥ ·) := by
  apply measurable_pi_lambda; intro i
  change Measurable (fun y : V n => ∑ j, A i j * y j)
  fun_prop

private theorem dual_vector (L : StrongDual ℝ (V n)) : ∃ a : V n, ∀ y, L y = a ⬝ᵥ y := by
  let a := fun i : Fin n => L.comp (.single ℝ (fun _ : Fin n => ℝ) i) 1
  refine ⟨a, fun y => ?_⟩
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n => ℝ) L y]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (L.comp (.single ℝ (fun _ : Fin n => ℝ) i)).map_smul (y i) (1 : ℝ)
  simpa [a, smul_eq_mul, mul_comm] using h

private def phase (x : ℝ) := Complex.exp (↑x * Complex.I)

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

private theorem characteristic (m : V n) (G : Mat n n) (hG : G.PosSemidef) (u : V n) :
    (∫ y, phase (u ⬝ᵥ y) ∂law m G) =
      Complex.exp (↑(u ⬝ᵥ m) * Complex.I - ↑(u ⬝ᵥ G *ᵥ u) / 2) := by
  let z := Complex.I • ofR u
  have hd (x : V n) : ofR u ⬝ᵥ ofR x = (u ⬝ᵥ x : ℝ) :=
    (Complex.ofRealHom.map_dotProduct u x).symm
  have hz (x : V n) : z ⬝ᵥ ofR x = ↑(u ⬝ᵥ x) * Complex.I := by simp [z, hd, mul_comm]
  have hv : ofR (G *ᵥ u) = G.map Complex.ofRealHom *ᵥ ofR u := funext (Complex.ofRealHom.map_mulVec G u)
  have hq : z ⬝ᵥ G.map Complex.ofRealHom *ᵥ z = -(↑(u ⬝ᵥ G *ᵥ u) : ℂ) := by
    simp only [z, mulVec_smul, ← hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, hd,
      ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  simp only [phase, ← hz, (full_gaussian m G hG z).2, hq]
  congr 1
  rw [hz]
  ring

private theorem joint_ext {μ ν : Measure (V r × V n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (u : V r) (v : V n), (∫ p, phase (u ⬝ᵥ p.1 + v ⬝ᵥ p.2) ∂μ) =
      ∫ p, phase (u ⬝ᵥ p.1 + v ⬝ᵥ p.2) ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨u, hu⟩ := dual_vector (L.comp (ContinuousLinearMap.inl ℝ (V r) (V n)))
  obtain ⟨v, hv⟩ := dual_vector (L.comp (ContinuousLinearMap.inr ℝ (V r) (V n)))
  simpa only [charFunDual_apply, ← L.comp_inl_add_comp_inr, hu, hv, phase] using h u v

private def bil (A : Mat r n) (x : V r) (y : V n) : ℝ := x ⬝ᵥ A *ᵥ y

private theorem bil_left (A : Mat s n) (G : Mat n r) (x : V s) (y : V r) :
    bil G (Aᵀ *ᵥ x) y = bil (A*G) x y := by
  simp only [bil, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]

private theorem bil_right (A : Mat n r) (G : Mat s r) (x : V s) (y : V n) :
    bil G x (Aᵀ *ᵥ y) = bil (G*Aᵀ) x y := by simp only [bil, mulVec_mulVec]

private theorem bil_add_left (G : Mat s r) (a b : V s) (v : V r) :
    bil G (a+b) v = bil G a v + bil G b v := by simp [bil, add_dotProduct]

private theorem bil_add_right (G : Mat s r) (u : V s) (a b : V r) :
    bil G u (a+b) = bil G u a + bil G u b := by simp [bil, mulVec_add, dotProduct_add]

private theorem bil_sub_matrix (G H : Mat s r) (u : V s) (v : V r) :
    bil (G-H) u v = bil G u v - bil H u v := by simp [bil, sub_mulVec, dotProduct_sub]

private theorem transpose_dot (D : Mat r n) (u : V r) (y : V n) :
    Dᵀ *ᵥ u ⬝ᵥ y = u ⬝ᵥ D *ᵥ y := by rw [mulVec_transpose, dotProduct_mulVec]

/-- Mean of the normal coordinates on the affine fiber `D y = a`. -/
def seamMean (m : V n) (G : Mat n n) (D : Mat r n) (a : V r) : V n :=
  m + (G * Dᵀ * (D * G * Dᵀ)⁻¹) *ᵥ (a - D *ᵥ m)

/-- Covariance of the Gaussian fluctuations tangent to the fiber. -/
def seamCov (G : Mat n n) (D : Mat r n) : Mat n n :=
  G - G * Dᵀ * (D * G * Dᵀ)⁻¹ * D * G

private theorem cov_blocks {G : Mat n n} (hG : G.PosDef) (D : Mat r n)
    (hD : Function.Injective D.vecMul) :
    let M := D * G * Dᵀ
    let B := G * Dᵀ * M⁻¹
    let K := seamCov G D
    M.PosDef ∧ K.PosSemidef ∧ B*M = G*Dᵀ ∧ M*Bᵀ = D*G ∧ K = G-B*M*Bᵀ := by
  let M := D * G * Dᵀ
  let B := G * Dᵀ * M⁻¹
  let K := seamCov G D
  change M.PosDef ∧ K.PosSemidef ∧ B*M = G*Dᵀ ∧ M*Bᵀ = D*G ∧ K = G-B*M*Bᵀ
  have hm : M.PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hG.mul_mul_conjTranspose_same hD
  have hbm : B * M = G * Dᵀ := M.nonsing_inv_mul_cancel_right _ (isUnit_iff_ne_zero.mpr hm.det_pos.ne')
  have hm' : Mᵀ = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using hm.isHermitian.eq
  have hg' : Gᵀ = G := by simpa only [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hmb : M * Bᵀ = D * G := by
    simpa only [transpose_mul, hm', hg', transpose_transpose] using congrArg transpose hbm
  have hK : K = G - B*M*Bᵀ := by
    change G - B * D * G = _
    rw [Matrix.mul_assoc B M, hmb, Matrix.mul_assoc B D]
  have hkd : K * Dᵀ = 0 := by
    change (G - B * D * G) * Dᵀ = 0
    rw [Matrix.sub_mul, Matrix.mul_assoc B D G, Matrix.mul_assoc B (D * G) Dᵀ]
    change G * Dᵀ - B * M = 0
    rw [hbm, sub_self]
  let P := 1 - B*D
  have hp : P * G = K := by simp [P, K, seamCov, B, M, sub_mul]
  have hes : P * G * Pᵀ = K := by
    rw [hp]
    simp only [P, transpose_sub, transpose_one, transpose_mul, mul_sub, mul_one,
      ← Matrix.mul_assoc, hkd, Matrix.zero_mul, sub_zero]
  refine ⟨hm, ?_, hbm, hmb, hK⟩
  rw [← hes]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hG.posSemidef.mul_mul_conjTranspose_same P

/-- Disintegrate the original joint law of `(D Y,Y)` by drawing the seam
value and then an independent centered fluctuation and translating it
by the conditional mean. The law of the seam carries its full mass. -/
theorem seam_joint_law (m : V n) (G : Mat n n) (hG : G.PosDef) (D : Mat r n)
    (hD : Function.Injective D.vecMul) :
    (law m G).map (fun y => (D *ᵥ y, y)) =
    ((law (D *ᵥ m) (D * G * Dᵀ)).prod (law 0 (seamCov G D))).map
      (fun p => (p.1, seamMean m G D p.1 + p.2)) := by
  let M := D * G * Dᵀ
  let B := G * Dᵀ * M⁻¹
  let K := seamCov G D
  let a₀ := D *ᵥ m
  obtain ⟨hM, hK, hBM, hMB, heK⟩ := cov_blocks hG D hD
  change M.PosDef at hM
  change K.PosSemidef at hK
  change B*M = G*Dᵀ at hBM
  change M*Bᵀ = D*G at hMB
  change K = G-B*M*Bᵀ at heK
  haveI : IsFiniteMeasure (law m G) := by unfold law; infer_instance
  haveI : IsFiniteMeasure (law a₀ M) := by unfold law; infer_instance
  haveI : IsFiniteMeasure (law 0 K) := by unfold law; infer_instance
  let f := fun (y : V n) => (D *ᵥ y, y)
  let g := fun p : V r × V n => (p.1, m + B *ᵥ (p.1-a₀) + p.2)
  change (law m G).map f = ((law a₀ M).prod (law 0 K)).map g
  have hf : Measurable f := (meas_mulVec D).prodMk measurable_id
  have hg : Measurable g := measurable_fst.prodMk
    ((measurable_const.add ((meas_mulVec B).comp (measurable_fst.sub_const a₀))).add measurable_snd)
  apply joint_ext
  intro u v
  have ht : Measurable (fun p : V r × V n => phase (u ⬝ᵥ p.1 + v ⬝ᵥ p.2)) := by
    unfold phase dotProduct
    fun_prop
  rw [integral_map hf.aemeasurable ht.aestronglyMeasurable, integral_map hg.aemeasurable ht.aestronglyMeasurable]
  let w := u + Bᵀ *ᵥ v
  let t := v ⬝ᵥ m - (Bᵀ *ᵥ v) ⬝ᵥ a₀
  have hf' (y : V n) : phase (u ⬝ᵥ (f y).1 + v ⬝ᵥ (f y).2) =
      phase ((Dᵀ *ᵥ u + v) ⬝ᵥ y) := by simp [f, add_dotProduct, transpose_dot]
  have hg' (p : V r × V n) : phase (u ⬝ᵥ (g p).1 + v ⬝ᵥ (g p).2) =
       (phase (w ⬝ᵥ p.1) * phase (v ⬝ᵥ p.2)) * phase t := by
    rw [← phase_add, ← phase_add]
    congr 1
    simp only [g, w, t, dotProduct_add, mulVec_sub, dotProduct_sub, add_dotProduct, transpose_dot]
    ring
  simp_rw [hf', hg']
  rw [integral_mul_const, integral_prod_mul (fun a => phase (w ⬝ᵥ a)) (fun e => phase (v ⬝ᵥ e)), characteristic _ _ hG.posSemidef,
    characteristic a₀ M hM.posSemidef, characteristic 0 K hK, dotProduct_zero]
  have hvar : bil G (Dᵀ *ᵥ u + v) (Dᵀ *ᵥ u + v) = bil M w w + bil K v v := by
    simp only [w, bil_add_left, bil_add_right, bil_left, bil_right, heK, bil_sub_matrix]
    rw [← Matrix.mul_assoc D G, ← Matrix.mul_assoc B M]
    change bil M u u + bil (G*Dᵀ) v u + (bil (D*G) u v + bil G v v) = _
    rw [hBM, hMB]
    ring
  have hmean : (Dᵀ *ᵥ u + v) ⬝ᵥ m = w ⬝ᵥ a₀ + t := by
    simp [w, t, a₀, add_dotProduct, transpose_dot]
  unfold bil at hvar
  rw [hvar, hmean, phase, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem translated_residual (c : V n) (K : Mat n n) :
    (law 0 K).map (c + ·) = law c K := by
  unfold law
  rw [Measure.map_map (measurable_const_add _) (measurable_const.add (meas_mulVec _))]
  congr 1
  funext x
  simp

/-- For every nonnegative measurable observable, integrate the normalized
Gaussian on the fiber first and then integrate the full seam marginal. -/
theorem seam_disintegration (m : V n) (G : Mat n n) (hG : G.PosDef) (D : Mat r n)
    (hD : Function.Injective D.vecMul) (F : V r × V n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y, F (D *ᵥ y, y) ∂law m G) =
      ∫⁻ a, ∫⁻ y, F (a,y) ∂law (seamMean m G D a) (seamCov G D)
        ∂law (D *ᵥ m) (D * G * Dᵀ) := by
  let K := seamCov G D
  let A := law (D *ᵥ m) (D * G * Dᵀ)
  haveI : IsFiniteMeasure (law 0 K) := by unfold law; infer_instance
  have hmean : Measurable (seamMean m G D) :=
    measurable_const.add ((meas_mulVec _).comp (measurable_id.sub_const _))
  have hg : Measurable (fun p : V r × V n => (p.1, seamMean m G D p.1 + p.2)) :=
    measurable_fst.prodMk ((hmean.comp measurable_fst).add measurable_snd)
  have hf : Measurable (fun y : V n => (D *ᵥ y, y)) := (meas_mulVec D).prodMk measurable_id
  rw [← lintegral_map hF hf, seam_joint_law m G hG D hD,
    lintegral_map hF hg]
  change (∫⁻ p, F (p.1, seamMean m G D p.1 + p.2) ∂A.prod (law 0 K)) = _
  rw [lintegral_prod (fun p : V r × V n => F (p.1, seamMean m G D p.1 + p.2)) (hF.comp hg).aemeasurable]
  apply lintegral_congr
  intro a
  rw [← translated_residual (seamMean m G D a) K]
  exact (lintegral_map (f := fun y => F (a,y)) (hF.comp measurable_prodMk_left)
    (measurable_const_add (seamMean m G D a))).symm

/-- Each specified conditional Gaussian is supported on its own seam,
including at any preassigned individual boundary value. -/
theorem seam_fiber_support (m : V n) (G : Mat n n) (hG : G.PosDef) (D : Mat r n)
    (hD : Function.Injective D.vecMul) (a : V r) :
    ∀ᵐ y ∂law (seamMean m G D a) (seamCov G D), D *ᵥ y = a := by
  let M := D * G * Dᵀ
  let B := G * Dᵀ * M⁻¹
  let K := seamCov G D
  obtain ⟨hM, hK, _, _, _⟩ := cov_blocks hG D hD
  change M.PosDef at hM
  change K.PosSemidef at hK
  have hDB : D*B = 1 := by
    change D * (G * Dᵀ * M⁻¹) = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hdk : D*K = 0 := by
    change D * (G-B*D*G) = 0
    rw [Matrix.mul_sub, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, hDB, Matrix.one_mul, sub_self]
  let R := CFC.sqrt K
  have hr : Rᵀ = R := by
    have h : R.PosSemidef := (CFC.sqrt_nonneg K).posSemidef
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have hdR : D*R = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hr,
      ← Matrix.mul_assoc, Matrix.mul_assoc D R R, CFC.sqrt_mul_sqrt_self K hK.nonneg,
      hdk, Matrix.zero_mul]
  let c := seamMean m G D a
  have hdc : D *ᵥ c = a := by
    change D *ᵥ (m + B *ᵥ (a-D *ᵥ m)) = a
    rw [mulVec_add, mulVec_mulVec, hDB, one_mulVec, add_sub_cancel]
  unfold law
  apply (ae_map_iff (measurable_const.add (meas_mulVec R)).aemeasurable
    (measurableSet_eq_fun (meas_mulVec D) measurable_const)).2
  exact Filter.Eventually.of_forall fun x => by
    change D *ᵥ (c + R *ᵥ x) = a
    rw [mulVec_add, hdc, mulVec_mulVec, hdR, zero_mulVec, add_zero]

end UV.SewnGaussianScores
