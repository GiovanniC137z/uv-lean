import UV.RemainingContactNorm
import UV.SpinorSpectralJet

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped Topology ENNReal RealInnerProductSpace
abbrev Op := DiracMomentum →L[ℝ] DiracMomentum
def shell (R : ℝ) := {k : DiracMomentum | ‖k‖ ∈ Ioo R (2*R)}

theorem polar {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ) :
    (∫ k in shell R, g ‖k‖) = 2*π^2 * ∫ r in R..2*R, r^3*g r := by
  have hball : volume (ball (0 : DiracMomentum) 1) =
      ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
    norm_num
  have hset : MeasurableSet (shell R) := measurableSet_Ioo.preimage measurable_norm
  rw [←integral_indicator hset]
  have iden : (shell R).indicator (fun k => g ‖k‖) =
      fun k : DiracMomentum => (Ioo R (2*R)).indicator g ‖k‖ := by
    ext k
    simp [indicator,shell]
  rw [iden,integral_fun_norm_addHaar volume ((Ioo R (2*R)).indicator g)]
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,Measure.real,hball,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π^2/2),smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  have eq : (fun r : ℝ => r^3*(Ioo R (2*R)).indicator g r) =
      (Ioo R (2*R)).indicator (fun r => r^3*g r) := by
    ext r
    simp [indicator]
  rw [eq,setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (show Ioo R (2*R) ⊆ Ioi 0 from fun _ h => hR.trans h.1),
    intervalIntegral.integral_of_le (by linarith : R ≤ 2*R),setIntegral_congr_set Ioo_ae_eq_Ioc]
  ring

variable {f p q : ℝ → ℝ} {e R : ℝ}

def J (e : ℝ) (p q : ℝ → ℝ) (k : DiracMomentum) : Op :=
  radialRankOneOperator (4*e^2*p (‖k‖^2)) (8*e^2*q (‖k‖^2)) k

theorem hessian (hf : ∀ u, 0 < u → HasDerivAt f (p u) u)
    (hp : ∀ u, 0 < u → HasDerivAt p (q u) u) (e : ℝ)
    (k : DiracMomentum) (hk : 0 < ‖k‖^2) (i j : Fin 4) :
    (J e p q k (EuclideanSpace.single j 1)) i =
      e^2*radialScalarHessian (fun x => 2*f x) k i j := by
  rw [radialScalarHessian_eq (fun u h => (hf u h).const_mul 2)
    (fun u h => (hp u h).const_mul 2) k hk]
  simp [J,radialRankOneOperator_apply,PiLp.add_apply,PiLp.smul_apply,
    EuclideanSpace.single_apply,EuclideanSpace.inner_single_right]
  split <;> ring

def profile (e : ℝ) (p q : ℝ → ℝ) (r : ℝ) :=
  max |4*e^2*p (r^2)| |4*e^2*p (r^2)+8*e^2*q (r^2)*r^2|

theorem profile_norm (e : ℝ) (p q : ℝ → ℝ) (k : DiracMomentum) :
    ‖J e p q k‖ = profile e p q ‖k‖ := radialRankOneOperator_norm _ _ _

theorem profile_cont (cp : ContinuousOn p (Ioi 0)) (cq : ContinuousOn q (Ioi 0))
    (e : ℝ) (hR : 0<R) : ContinuousOn (profile e p q) (Icc R (2*R)) := by
  have hm : MapsTo (fun x : ℝ => x^2) (Icc R (2*R)) (Ioi 0) := fun x h => pow_pos (hR.trans_le h.1) 2
  have pc := cp.comp (continuous_id.pow 2).continuousOn hm
  have qc := cq.comp (continuous_id.pow 2).continuousOn hm
  unfold profile
  exact continuous_max.comp_continuousOn (((continuousOn_const.mul pc).abs).prodMk
    (((continuousOn_const.mul pc).add ((continuousOn_const.mul qc).mul
      (continuous_id.pow 2).continuousOn)).abs))

theorem shell_bound (hf : ∀ u, 0 < u → HasDerivAt f (p u) u)
    (hp : ∀ u, 0 < u → HasDerivAt p (q u) u) (cq : ContinuousOn q (Ioi 0))
    (e : ℝ) (hR : 0<R) :
    e^2*(2*π^2)*R^2*|2*f ((2*R)^2)-2*f (R^2)| ≤ ∫ k in shell R, ‖J e p q k‖ := by
  have hle : R ≤ 2*R := by linarith
  have cp : ContinuousOn p (Ioi 0) := fun x h => (hp x h).continuousAt.continuousWithinAt
  have pc := profile_cont cp cq e hR
  have gc : ContinuousOn (fun r : ℝ => 4*r*p (r^2)) (Icc R (2*R)) :=
    (continuous_const.mul continuous_id).continuousOn.mul
      (cp.comp (continuous_id.pow 2).continuousOn (fun x h => pow_pos (hR.trans_le h.1) 2))
  have ft : (∫ r in R..2*R, 4*r*p (r^2)) = 2*f ((2*R)^2)-2*f (R^2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r : ℝ => 2*f (r^2)) ?_
      (gc.intervalIntegrable_of_Icc hle)
    rw [uIcc_of_le hle]
    intro x hx
    convert ((hf (x^2) (pow_pos (hR.trans_le hx.1) 2)).comp (h:=fun y : ℝ => y^2) x
      ((hasDerivAt_id' x).pow 2)).const_mul 2 using 1
    norm_num
    ring
  simp_rw [profile_norm]
  rw [polar hR,←ft,show e^2*(2*π^2)*R^2 = (2*π^2)*(e^2*R^2) by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hle)
    (by positivity : 0 ≤ e^2*R^2)).trans
  rw [←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hle
    ((continuousOn_const.mul gc.abs).intervalIntegrable_of_Icc hle)
    (((continuous_id.pow 3).continuousOn.mul pc).intervalIntegrable_of_Icc hle) ?_
  intro r hr
  have h := hR.trans_le hr.1
  calc
    _ = r*R^2*|4*e^2*p (r^2)| := by
      simp only [abs_mul,abs_of_pos h,abs_of_nonneg (sq_nonneg e)]
      ring
    _ ≤ r*r^2*profile e p q r := by
      exact mul_le_mul (by gcongr; exact hr.1) (le_max_left _ _) (abs_nonneg _) (by positivity)
    _ = _ := by ring


theorem shell_integrable (cp : ContinuousOn p (Ioi 0)) (cq : ContinuousOn q (Ioi 0))
    (e : ℝ) (hR : 0<R) : IntegrableOn (J e p q) (shell R) := by
  let K := closedBall (0 : DiracMomentum) (2*R) ∩ {k | R ≤ ‖k‖}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hs : shell R ⊆ K := by
    intro k h
    exact ⟨by rw [mem_closedBall,dist_zero_right]; exact h.2.le,h.1.le⟩
  have hm : K ⊆ momentumExterior 0 := fun k h => hR.trans_le h.2
  have hj := radialContactOperator_continuousOn e (fun x => p x/2)
    (fun x => q x/2) le_rfl (by simpa using cp.div_const 2) (by simpa using cq.div_const 2)
  have iden : J e p q = radialContactOperator e (fun x => p x/2) (fun x => q x/2) := by
    funext k
    unfold J radialContactOperator
    congr 1 <;> ring
  rw [iden]
  exact ((hj.mono hm).integrableOn_compact hc).mono_set hs

theorem compensation (hf : ∀ u, 0 < u → HasDerivAt f (p u) u)
    (hp : ∀ u, 0 < u → HasDerivAt p (q u) u) (cq : ContinuousOn q (Ioi 0))
    (hd : Tendsto (fun R : ℝ => 2*f ((2*R)^2)-2*f (R^2)) atTop (𝓝 (4*log 2)))
    (e : ℝ) (M : DiracMomentum → Op) {r₀ : ℝ}
    (ht : IntegrableOn (fun k => J e p q k + M k) (momentumExterior r₀)) :
    ENNReal.ofReal (4*e^2*(2*π^2)*log 2) ≤
      liminf (fun R : ℝ => ENNReal.ofReal ((∫ k in shell R, ‖M k‖)/R^2)) atTop := by
  let T := fun k => J e p q k + M k
  let C := ∫ k in momentumExterior r₀, ‖T k‖
  have hc : Tendsto (fun R : ℝ => C/R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have dl := (hd.abs.const_mul (e^2*(2*π^2))).sub hc
  rw [abs_of_nonneg (by positivity : 0 ≤ 4*log 2),
    show e^2*(2*π^2)*(4*log 2)-0 = 4*e^2*(2*π^2)*log 2 by ring] at dl
  apply le_trans (le_of_eq (ENNReal.tendsto_ofReal dl).liminf_eq.symm)
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop r₀] with R hR hr
  have sub : shell R ⊆ momentumExterior r₀ := fun k h => hr.trans h.1
  have it : IntegrableOn T (shell R) := ht.mono_set sub
  have ij := shell_integrable (fun x h => (hp x h).continuousAt.continuousWithinAt) cq e hR
  have im : IntegrableOn M (shell R) := by
    simpa [T,Pi.sub_def] using it.sub ij
  have h₁ : (∫ k in shell R, ‖T k‖) ≤ C :=
    setIntegral_mono_set ht.norm (.of_forall fun k => norm_nonneg _) (.of_forall fun _ h => sub h)
  have h₂ : (∫ k in shell R, ‖J e p q k‖) ≤ (∫ k in shell R, ‖T k‖) + ∫ k in shell R, ‖M k‖ := by
    rw [←integral_add it.norm im.norm]
    exact integral_mono ij.norm (it.norm.add im.norm) (fun k => by
      simpa [T] using norm_sub_le (T k) (M k))
  apply ENNReal.ofReal_le_ofReal
  rw [sub_le_iff_le_add,←add_div,le_div_iff₀ (by positivity)]
  have h₃ := shell_bound hf hp cq e hR
  linarith only [h₃,h₂,h₁]

end UV.SpinorSpectral
