import UV.PhotonLimitLaw

/-! Uniform continuity of bounded Weyl insertions in the mean-square norm. The estimate does not use Gaussianity of the interacting law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Law
open SlabPhoton.Vacuum

theorem character_distance (x y:ℝ): ‖character x-character y‖≤2*‖x-y‖:=by
  by_cases h:‖x-y‖≤1
  · have a:character x-character y=(character (x-y)-1)*character y:=by
      rw [sub_mul,one_mul,character,character,character,←Complex.exp_add]
      push_cast
      ring_nf
    rw [a,norm_mul,show ‖character y‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
    have b:‖((x-y:ℝ):ℂ)*Complex.I‖=‖x-y‖:=by simp only [norm_mul,Complex.norm_real,
      Complex.norm_I,mul_one]
    exact (Complex.norm_exp_sub_one_le (b.trans_le h)).trans_eq (congrArg (2*·) b)
  have p:=norm_sub_le (character x) (character y)
  simp only [character,Complex.norm_exp_ofReal_mul_I] at p
  exact p.trans (by linarith)

variable (D:Law)

theorem weyl_int (x:D.H):Integrable (fun a=>character (x a)) D.μ:=
  (integrable_const (1:ℝ)).mono'
    (character_cont.comp_aestronglyMeasurable (Lp.memLp x).1)
    (ae_of_all _ fun _=>(Complex.norm_exp_ofReal_mul_I _).le)

theorem weyl_dist (x y:D.H):dist (D.weyl x) (D.weyl y)≤2*dist x y:=by
  rw [weyl,weyl,dist_eq_norm,dist_eq_norm,←integral_sub (D.weyl_int x) (D.weyl_int y)]
  refine (norm_integral_le_of_norm_le ((D.first (x-y)).norm.const_mul 2) ?_).trans ?_
  swap
  · rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (D.mean_abs _) (by norm_num)
  filter_upwards [Lp.coeFn_sub x y] with i h
  rw [h,Pi.sub_apply]
  exact character_distance _ _

end Law
end UV.PhotonLimit
