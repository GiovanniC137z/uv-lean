import UV.RestShellPair
import UV.ContinueHeatMaxwellSignSphere
import UV.ContinueFiveBallSharp

/-! Four Euclidean sector-plane coordinates and a fifth normal coordinate
belong to the same normalized ball draw. The formula holds in every
orthonormal frame, and the fifth coordinate is a unit vector. -/
noncomputable section
namespace UV.RestShell
open MeasureTheory Real UV.SectorPlane
open scoped RealInnerProductSpace

abbrev Euclidean := EuclideanPlaneMomentum

def fiveCoordinateMark {ι : Type*} [Fintype ι] (T : Euclidean →ₗᵢ[ℝ] WilsonBallSpace ι)
    (n : UnitVector (WilsonBallSpace ι))
    (L m : ℝ) (q : Euclidean) : ℂ :=
  ∫ y : WilsonBallSpace ι, Complex.exp (Complex.I * (L*(⟪q,T.toContinuousLinearMap.adjoint y⟫+
    ⟪n.val,y⟫*(‖q‖^2/(2*m))) : ℝ)) ∂(wilsonBallMeasure ι)

def virtuality (m X : ℝ) := X+X^2/(4*m^2)

/-- Every choice of four orthonormal coordinates and a fifth normal in
one ball draw has this radial characteristic, in any ambient dimension. -/
theorem five_coordinate_axis {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (T : Euclidean →ₗᵢ[ℝ] WilsonBallSpace ι) (n : UnitVector (WilsonBallSpace ι))
    (orth : ∀ q, ⟪T q,n.val⟫=0) (L m : ℝ) (q : Euclidean) :
    fiveCoordinateMark T n L m q =
      normalShellCharacteristic (EuclideanSpace.single j (L*sqrt (virtuality m (‖q‖^2)))) := by
  let X := ‖q‖^2
  let p := T q+(X/(2*m)) • n.val
  have hp : ‖p‖^2=virtuality m X := by
    dsimp only [p]
    rw [norm_add_sq_real,real_inner_smul_right,orth,norm_smul,T.norm_map,n.property]
    simp only [Real.norm_eq_abs,mul_one,mul_zero,add_zero,sq_abs,div_pow,virtuality,X]
    ring
  have hr : sqrt (virtuality m X)=‖p‖ := by rw [←hp,Real.sqrt_sq (norm_nonneg _)]
  change fiveCoordinateMark T n L m q=normalShellCharacteristic (EuclideanSpace.single j (L*sqrt (virtuality m X)))
  rw [hr]
  calc _ = normalShellCharacteristic (L • p) := by
             unfold fiveCoordinateMark normalShellCharacteristic
             apply integral_congr_ae
             exact ae_of_all _ fun y => by
               simp only [p,real_inner_smul_left,inner_add_left,T.toContinuousLinearMap.adjoint_inner_right,X]
               rw [mul_comm ⟪n.val,y⟫]; rfl
       _ = _ := normal_shell_characteristic_radial (by
         simp [norm_smul,EuclideanSpace.norm_single,Real.norm_eq_abs])

theorem five_coordinates (T : Euclidean →ₗᵢ[ℝ] BallSpace) (n : UnitVector BallSpace)
    (orth : ∀ q, ⟪T q,n.val⟫=0) (L m : ℝ) (q : Euclidean) :
    fiveCoordinateMark T n L m q=squaredMark L (virtuality m (‖q‖^2)) := by
  rw [five_coordinate_axis (0:Fin 248) T n orth L m q,
    squaredMark_real L (by unfold virtuality; positivity),DiracTransfer.ballMark,
    normal_shell_characteristic_real]

theorem five_coordinate_continuation (L : ℝ) {m : ℝ} (hm : 0<m) (S : ℝ)
    (physical : S≤0 ∨ 4*m^2≤S) :
    squaredMark L (virtuality m (-S)) = (chargedFactor L m (S/(4*m^2)) : ℂ) := by
  let τ := S/(4*m^2)
  have ray : 0≤τ*(τ-1) := by
    rcases physical with h | h
    · have hτ : τ≤0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
      exact mul_nonneg_of_nonpos_of_nonpos hτ (by linarith)
    · have hτ : 1≤τ := (le_div_iff₀ (by positivity)).mpr (by simpa using h)
      exact mul_nonneg (zero_le_one.trans hτ) (sub_nonneg.mpr hτ)
  have ident : virtuality m (-S)=(2*m)^2*(τ*(τ-1)) := by
    dsimp [virtuality,τ]; field_simp; ring
  rw [squaredMark_real L (ident ▸ mul_nonneg (sq_nonneg _) ray),ident,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤2*m)]
  change (DiracTransfer.ballMark _ : ℂ)=(DiracTransfer.ballMark (2*L*m*sqrt (τ*(τ-1))) : ℂ)
  congr 2; ring

theorem axis_virtuality_decay {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (hd : 2≤Fintype.card ι)
    {L m : ℝ} (hL : 0<L) (hm : 0<m) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 0≤X →
      ‖normalShellCharacteristic (EuclideanSpace.single j (L*sqrt (virtuality m X)))‖ ≤
        C/(1+L*X/(2*m))^(((Fintype.card ι:ℝ)+1)/2) := by
  obtain ⟨C,hC,h⟩ := normal_shell_characteristic_sharp ι hd
  refine ⟨C,hC,fun X hx => ?_⟩
  have pos : 0≤virtuality m X := by unfold virtuality; positivity
  have lb : X/(2*m) ≤ sqrt (virtuality m X) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt pos,div_pow,virtuality, show (2*m)^2=4*m^2 by ring]
    linarith
  apply (h (EuclideanSpace.single j (L*sqrt (virtuality m X)))).trans
  simp only [EuclideanSpace.norm_single,Real.norm_of_nonneg (mul_nonneg hL.le (Real.sqrt_nonneg _))]
  apply div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos (by positivity) _)
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left lb hL.le, mul_div_assoc L X (2*m)]

theorem five_coordinate_decay {L m : ℝ} (hL : 0<L) (hm : 0<m) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 0≤X →
      ‖squaredMark L (virtuality m X)‖ ≤ C/(1+L*X/(2*m))^((249:ℝ)/2) := by
  obtain ⟨C,hC,h⟩ := axis_virtuality_decay (0:Fin 248) (by rw [Fintype.card_fin]; decide) hL hm
  refine ⟨C,hC,fun X hx => ?_⟩
  rw [squaredMark_real L (by unfold virtuality; positivity),DiracTransfer.ballMark,
    normal_shell_characteristic_real]
  simpa only [Fintype.card_fin,Nat.cast_ofNat,show ((248:ℝ)+1)=249 by norm_num] using h X hx

/-- The 248-dimensional Bessel decay controls the two physical ends of
the charged form factor with the same power. -/
theorem charged_factor_decay {L m : ℝ} (hL : 0<L) (hm : 0<m) :
    ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 2≤|τ| →
      |chargedFactor L m τ| ≤ C/(1+L*m*|τ|)^((249:ℝ)/2) := by
  obtain ⟨C,hC,h⟩ := normal_shell_characteristic_sharp (Fin 248) (by rw [Fintype.card_fin]; decide)
  refine ⟨C,hC,fun τ hτ => ?_⟩
  have sqle : (|τ|/2)^2 ≤ τ*(τ-1) := by
    rw [div_pow,sq_abs]
    by_cases hp : 0≤τ
    · rw [abs_of_nonneg hp] at hτ
      nlinarith only [mul_nonneg hp (sub_nonneg.mpr hτ),hp]
    · nlinarith [sq_nonneg τ]
  have lb : |τ|/2 ≤ sqrt (τ*(τ-1)) :=
    (Real.le_sqrt (by positivity) ((sq_nonneg _).trans sqle)).mpr sqle
  let a := 2*L*m*sqrt (τ*(τ-1))
  have ha : 0≤a := by dsimp [a]; positivity
  apply (Complex.abs_re_le_norm _).trans ((h (EuclideanSpace.single (0:Fin 248) a)).trans ?_)
  simp only [EuclideanSpace.norm_single,Real.norm_of_nonneg ha,Fintype.card_fin,Nat.cast_ofNat]
  norm_num only
  apply div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos (by positivity) _)
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  dsimp [a]; nlinarith only [mul_le_mul_of_nonneg_left lb (show 0≤2*L*m by positivity)]

end UV.RestShell
