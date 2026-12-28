import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboPrepare
import UV.ZeroKuboProduct

/-! The four unit axes give the physical Maxwell norm. The unused slots do not contribute to the connection. No scale grows with the number of modes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open private frequency_ge_one from UV.HeatLinkMaxwellModes
variable {R a : ℝ} (hr : 0<R) (ha : 0<a) {I : Type} [Fintype I]
    (k : I → MeanZeroMode) (X : Slots I → ℝ)

theorem input_price : vpower (input X)≤power X := by
  rw [vpower,power,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type]
  apply le_trans _ (Finset.single_le_sum (f:=fun j : Fin 2 => ∑ l,X (i,j,l)^2)
    (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
  simp only [input,EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,le_refl]

theorem norm_transverse (p : MeanZeroMode) (x : V) : ‖transverse p x‖≤‖x‖ :=
  ((transverse p).le_opNorm x).trans ((mul_le_mul_of_nonneg_right
    (ℝ ∙ phaseVector p)ᗮ.starProjection_norm_le (norm_nonneg x)).trans_eq (one_mul _))

include ha
theorem feed_bound (p : MeanZeroMode) (x : V) :
    latticeFrequency p*‖loadMode hr a p x‖ ≤ normalize hr*‖x‖ := by
  have hp := zero_lt_one.trans_le (frequency_ge_one p)
  have hv := vol_pos hr
  have hn : 0<normalize hr := by unfold normalize;positivity
  have hs : 0≤screen a R p := (exp_pos _).le
  have hu : screen a R p≤1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hp.le)
  rw [loadMode,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0≤normalize hr*screen a R p/latticeFrequency p),←mul_assoc,
    mul_div_cancel₀ _ hp.ne']
  exact mul_le_mul (mul_le_of_le_one_right hn.le hu) (norm_transverse p x)
    (norm_nonneg _) hn.le

theorem strength_bound : vol hr * strength k (feeds hr a k X) ≤ R^2*power X := by
  have h : strength k (feeds hr a k X) ≤ normalize hr^2*vpower (input X) := by
    rw [strength,vpower,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    have ht := zero_lt_one.trans_le (frequency_ge_one (k i))
    exact pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg _)) (feed_bound hr ha _ _) _
  apply (mul_le_mul_of_nonneg_left h (vol_pos hr).le).trans
  rw [←mul_assoc,normalizing]
  exact mul_le_mul_of_nonneg_left (input_price X) (sq_nonneg _)

theorem controlled (hk : Function.Injective k) :
    Controlled (finiteField hr a k X) (4*power X) := by
  let Z := feeds hr a k X
  have h := strength_bound hr ha k X
  have hX : 0≤power X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by positivity,?_,?_⟩
  · change (∫ x,‖wave R k Z x‖^2 ∂cellVolume (frame hr)) ≤ _
    rw [(wave_integral hr k Z hk).2]
    apply (mul_le_mul_of_nonneg_left (power_le k Z) (vol_pos hr).le).trans
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  intro d
  apply (translation_price hr k Z hk d).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_left h
    (show 0≤4*(‖d‖/R)^2 by positivity)).trans_eq ?_)
  · unfold Z;exact le_of_eq (by ring)
  field_simp

end UV.SlabPhoton.Harmonics
