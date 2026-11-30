import UV.ThermalPairInteractionPairProjection
import UV.ThermalPairGraphMagnetic
import UV.ThermalPairCARTrace

/-! Operator norm expansion of a projected charged pair creation
vertex on the genuine joint occupation space. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real UV.SectorPlane MeasureTheory
open scoped ComplexConjugate

private theorem sharp_norm (a : Fin 4) (p : OrderedHopWinding) : ‖torusMode a p‖≤1 := by
  have e := torus_mode_car a p p
  rw [if_pos rfl] at e
  simpa using (car_field_norm (torusMode a p) (s:=1) zero_le_one (by simpa using e)).1

def sharpPair (s t : Fin 2) (p : OrderedHopWinding × OrderedHopWinding) : EndOp :=
  (torusMode (s.castAdd 2) p.1).adjoint*(torusMode (Fin.natAdd 2 t) p.2).adjoint

/-- The two sharp creation factors are the same CAR modes as in the
physical ordered trace. The two species keep their separate spin slots. -/
theorem sharpPair_car (s t : Fin 2) (p : OrderedHopWinding × OrderedHopWinding) :
    sharpPair s t p =
      CARTrace.mode true (s.castAdd 2,p.1)*CARTrace.mode true (Fin.natAdd 2 t,p.2) := by
  simp only [sharpPair,torusMode,occupation_adjoint,CARTrace.mode,if_true]

private theorem sharpPair_norm (s t : Fin 2) (p : OrderedHopWinding × OrderedHopWinding) :
    ‖sharpPair s t p‖≤1 :=
  (norm_mul_le ..).trans (by
    simpa [sharpPair] using
      mul_le_mul (sharp_norm (s.castAdd 2) p.1) (sharp_norm (Fin.natAdd 2 t) p.2)
        (norm_nonneg _) zero_le_one)

def standingPairVertex {d : ℝ} (hd : 0<d) (L κ r : ℝ) (j : MaxwellMode) (s t : Fin 2)
    (p : OrderedHopWinding × OrderedHopWinding) : ℂ :=
  ((Graph.heat d (κ*r) p.1*Graph.heat d (κ*r) p.2/sqrt (L^3):ℝ):ℂ)*
    standingTransfer j.2 (p.1+p.2)*spinPair (polarization hd j) s t

def standingSpinCreation {d : ℝ} (hd : 0<d) (L κ r : ℝ) (j : MaxwellMode) (s t : Fin 2)
    (z : Space) : EndOp :=
  (conj (standingMode hd L j z)*spinPair (direction z) s t) •
    ((torusField (s.castAdd 2) d (L^3) κ r (position L z)).adjoint*
      (torusField (Fin.natAdd 2 t) d (L^3) κ r (position L z)).adjoint)

set_option maxHeartbeats 800000 in
/-- The integral of each spin entry equals its absolutely convergent
operator-norm series with the actual two-endpoint vertex coefficient. -/
theorem standing_spin_creation_series {L κ r : ℝ} (hL : 0<L) (hκ : 0<κ*r)
    (j : MaxwellMode) (s t : Fin 2) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let C := fun p => standingPairVertex hd L κ r j s t p • sharpPair s t p
    Integrable (standingSpinCreation hd L κ r j s t) (measure L) ∧
      Summable (fun p => ‖C p‖) ∧
      (∫ z,standingSpinCreation hd L κ r j s t z ∂measure L)=∑' p,C p := by
  intro d hd C
  let V := L^3
  let v := standingMode hd L j
  let u (i : OrderedHopWinding) := Graph.heat d (κ*r) i/sqrt V
  let H (z : Space) (i : OrderedHopWinding) := heatCoefficient d V κ r (position L z) i
  let D (z : Space) := conj (v z)*spinPair (direction z) s t
  let F (p : OrderedHopWinding × OrderedHopWinding) (z : Space) :=
    (D z*conj (H z p.1*H z p.2)) • sharpPair s t p
  have nonneg (i) : 0≤u i := by dsimp [u,Graph.heat]; positivity
  have sumU : Summable u := (Graph.heat_summable hd hκ).div_const _
  have weight (z : Space) (i : OrderedHopWinding) : ‖H z i‖=u i := by
    simp only [H,u,Graph.heat,Graph.radius,heatCoefficient,norm_mul,Complex.norm_exp,Complex.mul_re,
      Complex.I_re,zero_mul,Complex.ofReal_im,mul_zero,sub_zero,exp_zero,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (exp_pos _).le (sqrt_nonneg V))]
  have hD (z : Space) : ‖D z‖≤‖v z‖*sqrt 2 := by
    dsimp only [D]
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (Graph.spin_entry (direction z) s t) (norm_nonneg _)
  have majorant (p : OrderedHopWinding × OrderedHopWinding) (z : Space) :
      ‖F p z‖≤(u p.1*u p.2)*(‖v z‖*sqrt 2) := by
    have w : ‖conj (H z p.1*H z p.2)‖=u p.1*u p.2 := by
      rw [RCLike.norm_conj,norm_mul,weight,weight]
    dsimp only [F]
    rw [norm_smul,norm_mul,w]
    calc
      _ ≤ ‖D z‖*(u p.1*u p.2) :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (mul_nonneg (nonneg p.1) (nonneg p.2)))
          (sharpPair_norm s t p)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hD z) (mul_nonneg (nonneg p.1) (nonneg p.2))
  have vI : Integrable (fun z => ‖v z‖) (measure L) :=
    (memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent (by norm_num))).norm
  have HD (i : OrderedHopWinding) : AEStronglyMeasurable (fun z => H z i) (measure L) :=
    ((show Continuous (fun x => heatCoefficient d V κ r x i) by unfold heatCoefficient; fun_prop).stronglyMeasurable.comp_measurable
      (position_measurable L)).aestronglyMeasurable
  have aD : AEStronglyMeasurable D (measure L) := by
    apply (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).mul
    exact (((continuous_of_discreteTopology (f := fun c : Fin 3 => spinPair (direction (c,0)) s t)).comp
      continuous_fst).aestronglyMeasurable)
  have fI (p : OrderedHopWinding × OrderedHopWinding) : Integrable (F p) (measure L) := by
    apply ((vI.mul_const (sqrt 2)).const_mul (u p.1*u p.2)).mono'
      ((aD.mul (Complex.continuous_conj.comp_aestronglyMeasurable ((HD p.1).mul (HD p.2)))).smul
        aestronglyMeasurable_const)
    exact ae_of_all _ (majorant p)
  have seriesNorm : Summable (fun p => ∫ z, ‖F p z‖ ∂measure L) := by
    apply ((sumU.mul_of_nonneg sumU nonneg nonneg).mul_right
      (∫ z,‖v z‖*sqrt 2 ∂measure L)).of_nonneg_of_le (fun p => integral_nonneg (fun _ => norm_nonneg _))
    intro p
    rw [←integral_const_mul]
    exact integral_mono (fI p).norm ((vI.mul_const _).const_mul _) (majorant p)
  have projection (p : OrderedHopWinding × OrderedHopWinding) :
      (∫ z,F p z ∂measure L)=C p := by
    rw [show (∫ z,F p z ∂measure L)=(∫ z,D z*conj (H z p.1*H z p.2) ∂measure L) • sharpPair s t p
        from integral_smul_const ..]
    have e : (∫ z,D z*conj (H z p.1*H z p.2) ∂measure L)=standingPairVertex hd L κ r j s t p := by
      simpa only [D,H,v,standingPairVertex,mul_assoc] using standing_heat_pair_routing hL κ r j p.1 p.2 s t
    rw [e]
  have pointwise (z : Space) :
      standingSpinCreation hd L κ r j s t z=∑' p,F p z := by
    let A (a : Fin 4) (p : OrderedHopWinding) := (conj (H z p)) • (torusMode a p).adjoint
    have aS (a : Fin 4) : Summable (fun p => ‖A a p‖) := by
      apply sumU.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro p
      dsimp only [A]
      rw [norm_smul,RCLike.norm_conj,weight]
      exact mul_le_of_le_one_right (nonneg p) (by simpa using sharp_norm a p)
    have adj (a : Fin 4) : (torusField a d V κ r (position L z)).adjoint = ∑' p,A a p := by
      rw [←ContinuousLinearMap.star_eq_adjoint]
      change star (∑' p,H z p • torusMode a p)=_
      rw [tsum_star]
      simp only [A,star_smul,ContinuousLinearMap.star_eq_adjoint,Complex.star_def]
    unfold standingSpinCreation
    rw [adj,adj,tsum_mul_tsum_of_summable_norm (aS _) (aS _)]
    rw [←(summable_mul_of_summable_norm (aS (s.castAdd 2)) (aS (Fin.natAdd 2 t))).tsum_const_smul (D z)]
    apply tsum_congr
    intro p
    change D z • (((conj (H z p.1)) • (torusMode (s.castAdd 2) p.1).adjoint)*
        ((conj (H z p.2)) • (torusMode (Fin.natAdd 2 t) p.2).adjoint))=F p z
    rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,smul_smul]
    simp only [F,map_mul,sharpPair]
    congr 1
    ring


  have sumProd : Summable (fun p : OrderedHopWinding × OrderedHopWinding => u p.1*u p.2) :=
    sumU.mul_of_nonneg sumU nonneg nonneg
  have abs (z : Space) : Summable (fun p => ‖F p z‖) :=
    (sumProd.mul_right (‖v z‖*sqrt 2)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => majorant p z)
  refine ⟨?_,?_,?_⟩
  · apply ((vI.mul_const (sqrt 2)).const_mul (∑' p : OrderedHopWinding × OrderedHopWinding, u p.1*u p.2)).mono'
    · apply aestronglyMeasurable_of_tendsto_ae
        (Filter.atTop : Filter (Finset (OrderedHopWinding × OrderedHopWinding)))
        (f := fun I z => ∑ p ∈ I,F p z)
      · intro I
        exact I.aestronglyMeasurable_fun_sum (fun p _ => (fI p).1)
      · apply ae_of_all
        intro z
        rw [pointwise]
        exact (abs z).of_norm.hasSum
    · apply ae_of_all
      intro z
      rw [pointwise]
      exact (norm_tsum_le_tsum_norm (abs z)).trans
        (((abs z).tsum_le_tsum (fun p => majorant p z) (sumProd.mul_right _)).trans_eq
          tsum_mul_right)
  · apply seriesNorm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    rw [←projection]
    exact norm_integral_le_integral_norm _
  · simp_rw [pointwise,←projection]
    exact (integral_tsum_of_summable_integral_norm fI seriesNorm).symm


/-- The two charged creation and annihilation terms of a projected
Hermitian current have the same real standing-wave integration. -/
private theorem standing_projected_from_creation {d L κ r : ℝ}
    (hd : 0<d) (j : MaxwellMode)
    (h : Integrable (fun z : Space => conj (standingMode hd L j z) •
      torusCurrent d (L^3) κ r (position L z) (direction z)) (measure L)) :
    let v := standingMode hd L j
    let W := ∫ z, conj (v z) • torusCurrent d (L^3) κ r (position L z) (direction z) ∂measure L
    projection d (L^3) κ r (position L) direction v=W+W.adjoint := by
  intro v W
  let X (z : Space) := conj (v z) • torusCurrent d (L^3) κ r (position L z) (direction z)
  let A : EndOp →L⋆[ℂ] EndOp := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have eq :
      projection d (L^3) κ r (position L) direction v=∫ z,X z+A (X z) ∂measure L := by
    unfold projection
    apply integral_congr_ae
    filter_upwards [standing_mode_real hd L j] with z hz
    let T := torusCurrent d (L^3) κ r (position L z) (direction z)
    change conj (v z) • (T+star T)=conj (v z) • T+(conj (v z) • T).adjoint
    rw [smul_add,←ContinuousLinearMap.star_eq_adjoint,star_smul]
    simp only [Complex.star_def,Complex.conj_conj]
    rw [show conj (v z)=v z from hz]
  rw [eq,integral_add h (A.integrable_comp h),
    ContinuousLinearMap.integral_comp_commSL (L:=A) (by intro b c; simp) h]
  rfl

/-- The contribution of the pair-creation part of the standing current,
with the two heat factors and the actual unit polarization at every term. -/
def standingCurrentCreation {d : ℝ} (hd : 0<d) (L κ r : ℝ) (j : MaxwellMode) : EndOp :=
  ∑ s : Fin 2, ∑ t : Fin 2, ∑' p, standingPairVertex hd L κ r j s t p • sharpPair s t p

/-- The complete projected current as an operator-norm series and its
Hermitian adjoint. Absolute convergence for each spin pair is proved
by `standing_spin_creation_series`. -/
theorem standing_current_series {L κ r : ℝ} (hL : 0<L) (hκ : 0<κ*r) (j : MaxwellMode) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let W := standingCurrentCreation hd L κ r j
    projection d (L^3) κ r (position L) direction (standingMode hd L j)=W+W.adjoint := by
  intro d hd W
  let v := standingMode hd L j
  let F := standingSpinCreation hd L κ r j
  let P (s : Fin 2) (z : Space) := ∑ t : Fin 2,F s t z
  let X (z : Space) := ∑ s : Fin 2,P s z
  have termInt (s t : Fin 2) : Integrable (standingSpinCreation hd L κ r j s t) (measure L) :=
    (standing_spin_creation_series hL hκ j s t).1
  have pI (s : Fin 2) : Integrable (P s) (measure L) :=
    integrable_finset_sum (f := F s) Finset.univ (fun t _ => termInt s t)
  have xI : Integrable X (measure L) :=
    integrable_finset_sum (f := P) Finset.univ (fun s _ => pI s)
  have xSeries : (∫ z,X z ∂measure L)=W := by
    unfold X W standingCurrentCreation
    rw [integral_finset_sum (f := P) Finset.univ (fun s _ => pI s)]
    apply Finset.sum_congr rfl
    intro s _
    change (∫ z,∑ t : Fin 2,F s t z ∂measure L)=_
    rw [integral_finset_sum (f := F s) Finset.univ (fun t _ => termInt s t)]
    exact Finset.sum_congr rfl (fun t _ => (standing_spin_creation_series hL hκ j s t).2.2)
  have eq : X = fun z : Space => conj (v z) • torusCurrent d (L^3) κ r (position L z) (direction z) := by
    funext z
    simp only [X,P,F,torusCurrent,pairCreation,Finset.smul_sum,smul_smul,standingSpinCreation,v,ContinuousLinearMap.mul_def]
  have I : Integrable (fun z : Space =>
      conj (v z) • torusCurrent d (L^3) κ r (position L z) (direction z)) (measure L) := eq ▸ xI
  have P := standing_projected_from_creation hd j I
  change projection d (L^3) κ r (position L) direction v = _ + _ at P ⊢
  rw [←eq,xSeries] at P
  exact P

end UV.ThermalPair.Smeared.Interaction.Cube
