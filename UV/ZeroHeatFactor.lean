import UV.ZeroHeatRows

/-! Spectral realization of the displayed factorization
T = (1 - Δ)⁻² ((1 - Δ)² T) on the locked Euclidean four-torus.
The Laplacian has eigenvalue -‖k‖² on the normalized mode at k. -/

noncomputable section
open UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff
namespace UV.CellSpectrum

theorem spectral_rows {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (h : Summable (fun i => (w i)⁻¹^2))
    (hy : Summable (fun i => w i * ‖T.adjoint (b i)‖)) :
    ∃ P Q : H →L[ℂ] H, Summable (fun i => ‖P (b i)‖^2) ∧
      Summable (fun i => ‖Q (b i)‖^2) ∧
      (∀ x i, ⟪b i,P x⟫ = ((w i : ℂ)⁻¹) * ⟪b i,x⟫) ∧
      (∀ x i, ⟪b i,Q x⟫ = (w i : ℂ) * ⟪b i,T x⟫) ∧ T = P.comp Q := by
  let p (i) := (w i : ℂ)⁻¹ • b i
  let q (i) := (w i : ℂ) • T.adjoint (b i)
  have hp : Summable (fun i => ‖p i‖^2) := by
    simpa only [p,norm_smul,norm_inv,Complex.norm_real,fun i => Real.norm_of_nonneg (hw i).le,
      b.orthonormal.norm_eq_one,mul_one] using h
  have hq : Summable (fun i => ‖q i‖^2) := by
    simp only [q,norm_smul,Complex.norm_real,fun i => Real.norm_of_nonneg (hw i).le]
    refine (hy.mul_right (∑' i, w i * ‖T.adjoint (b i)‖)).of_nonneg_of_le
      (fun _ => sq_nonneg _) (fun i => ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hy.le_tsum i fun j _ => mul_nonneg (hw j).le
      (norm_nonneg _)) (mul_nonneg (hw i).le (norm_nonneg _))
  let P := rows b p hp
  let Q := rows b q hq
  have hP (x i) : ⟪b i,P x⟫ = (w i : ℂ)⁻¹ * ⟪b i,x⟫ := by
    simp [P,read_rows,p,inner_smul_left]
  have hQ (x i) : ⟪b i,Q x⟫ = (w i : ℂ) * ⟪b i,T x⟫ := by
    simp only [Q,read_rows,q,inner_smul_left,Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left]
  refine ⟨P,Q,rows_square b p hp,rows_square b q hq,hP,hQ,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply,b.repr_apply_apply,ContinuousLinearMap.comp_apply,hP,hQ,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hw i).ne')]

def laplaceSymbol (k : OSFourSpace) : ℝ := (1+‖k‖^2)^2

theorem laplace_tail (k : OSFourSpace) :
    (laplaceSymbol k)⁻¹^2 ≤ 16 * normalPacketWeight k := by
  have h : (1+‖k‖)^6 ≤ 16*((1+‖k‖^2)^2)^2 := calc
    _ ≤ (1+‖k‖)^8 := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg k)) (by decide)
    _ = ((1+‖k‖)^2)^4 := by ring
    _ ≤ (2*(1+‖k‖^2))^4 := pow_le_pow_left₀ (sq_nonneg _)
      (by nlinarith [sq_nonneg (‖k‖-1)]) _
    _ = _ := by ring
  rw [laplaceSymbol,normalPacketWeight,inv_pow,← one_div,← div_eq_mul_inv,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  exact h

theorem laplace_rapid (k : OSFourSpace) :
    laplaceSymbol k * ((1+‖k‖)^10)⁻¹ ≤ normalPacketWeight k := by
  have h : laplaceSymbol k ≤ ((1+‖k‖)^2)^2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg k]) _
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((1+‖k‖)^10)⁻¹)).trans_eq ?_
  unfold normalPacketWeight
  field_simp

variable (D : ChordFrame) {σ : ℝ} (hs : 0 < σ) (e : ℝ)
  {A : OSFourSpace → OSFourSpace} (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic D.basis A)

def elliptic (i : WholeIndex) : ℝ := laplaceSymbol (D.mom i.2)

theorem elliptic_sum : Summable (fun i => (elliptic D i)⁻¹^2) := by
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun _ => ?_,summable_of_finite_support (Set.toFinite _)⟩
  exact ((Chord.packet_sum D).mul_left 16).of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun k => laplace_tail (D.mom k))

include hp in
theorem weighted_spin (i j : Fin 4) :
    Summable (fun k => laplaceSymbol (D.mom k) *
      ‖scalarHop D hs e ha.continuous i j (cellBasis D k)‖) := by
  obtain ⟨C,hC,H⟩ := column_rapid D hs e i j ha hp 10
  refine ((Chord.packet_sum D).mul_left C).of_nonneg_of_le
    (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)) (fun k => ?_)
  refine (mul_le_mul_of_nonneg_left (H k) (show 0 ≤ laplaceSymbol (D.mom k)
    from sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (laplace_rapid _) hC

include hp in
theorem weighted_full :
    Summable (fun i => elliptic D i *
      ‖(fullHop D.basis hs e ha.continuous).adjoint (spinBasis D 4 i)‖) := by
  simp_rw [full_skew hs e ha.continuous hp,ContinuousLinearMap.neg_apply,norm_neg]
  refine (summable_prod_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))).mpr
    ⟨?_,summable_of_finite_support (Set.toFinite _)⟩
  intro j
  have h := summable_sum (s := Finset.univ) (fun i _ => weighted_spin D hs e ha hp i j)
  refine h.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)) fun k => ?_
  rw [spin_basis_vector]
  have hh := mul_le_mul_of_nonneg_left
    (norm_fiber D (fullHop D.basis hs e ha.continuous (injectSpin D j (cellBasis D k))))
    (show 0 ≤ laplaceSymbol (D.mom k) from sq_nonneg _)
  simpa only [elliptic,full_component,Finset.mul_sum] using hh

include hp in
theorem laplacian_factorization :
    let b := spinBasis D 4
    let T := fullHop D.basis hs e ha.continuous
    ∃ P Q : Fiber D 4 →L[ℂ] Fiber D 4, Summable (fun i => ‖P (b i)‖^2) ∧
      Summable (fun i => ‖Q (b i)‖^2) ∧
      (∀ x i, ⟪b i,P x⟫ = (elliptic D i : ℂ)⁻¹ * ⟪b i,x⟫) ∧
      (∀ x i, ⟪b i,Q x⟫ = (elliptic D i : ℂ) * ⟪b i,T x⟫) ∧ T = P.comp Q :=
  spectral_rows _ _ (elliptic D) (fun i => by unfold elliptic laplaceSymbol; positivity)
    (elliptic_sum D) (weighted_full D hs e ha hp)

end UV.CellSpectrum