import UV.RadialWardObstruction

/-! The local Dirac vertex and the radial power family at fixed
transfer. No shift of a divergent momentum integral is used. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

theorem power_slope {m d b ν : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hb : 0 < b) (hν : 0 ≤ ν) :
    TailSlope (potential (fun u => (1+u/d)^(-ν)) m b) := by
  have eq : potential (fun u => (1+u/d)^(-ν)) m b =
      fun r => log (r^2+m^2)/2 - (log b + (-ν)*log (1+r^2/d)) := by
    funext r
    rw [potential,log_div (by positivity) (by positivity),log_sqrt (by positivity),
      log_mul hb.ne' (by positivity),log_rpow (by positivity)]
  rw [eq]
  refine ⟨1 + 2*ν,Eventually.of_forall fun x => ?_⟩
  have h₂ : HasDerivAt (fun r : ℝ => r^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  have h := (((h₂.add_const (m^2)).log (by positivity)).div_const 2).sub
    (((((h₂.div_const d).const_add 1).log (by positivity)).const_mul (-ν)).const_add (log b))
  refine ⟨h.differentiableAt,?_⟩
  erw [h.deriv]
  have he : x*(2*x/(x^2+m^2)/2 - (0 + -ν*((2*x/d)/(1+x^2/d)))) =
      x^2/(x^2+m^2)+2*ν*(x^2/(d+x^2)) := by field_simp; ring
  simp only [zero_add] at he
  rw [he,abs_of_nonneg (by positivity)]
  exact add_le_add (div_le_one_of_le₀ (by nlinarith) (by positivity))
    (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))

theorem power_obstruction {m e d ν : ℝ} (hm : 0 < m) (he : e ≠ 0) (hd : 0 < d)
    (hν : 0 ≤ ν) {G : Vertex} (hw : Compatible (fun u => (1+u/d)^(-ν)) m G)
    {P : DiracMomentum} (hp : P ≠ 0) :
    QuadraticGrowth (fun k => ‖probe (fun u => (1+u/d)^(-ν)) m e G P k (k+P)‖) ∧
    ∃ i j, ¬ Integrable (fun k => component (fun u => (1+u/d)^(-ν)) m e G k (k+P) i j) :=
  fixed_growth hw hm zero_lt_one he (fun _ h => by positivity)
    (power_slope hm hd zero_lt_one hν) hp

def localVertex : Vertex := fun _ _ i => Complex.I • euclideanGamma i

theorem local_ward (m : ℝ) : Compatible (fun _ => 1) m localVertex := by
  intro p k _ _
  simp only [transferVertexContraction,localVertex,invLine,Complex.ofReal_one,
    inv_one,one_smul,freeDiracSymbol,add_sub_add_right_eq_sub,diracSlash,
    PiLp.sub_apply,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib,
    Finset.smul_sum,smul_comm Complex.I]

theorem local_obstruction {m e : ℝ} (hm : 0 < m) (he : e ≠ 0)
    {P : DiracMomentum} (hp : P ≠ 0) :
    QuadraticGrowth (fun k => ‖probe (fun _ => 1) m e localVertex P k (k+P)‖) ∧
    ∃ i j, ¬ Integrable (fun k => component (fun _ => 1) m e localVertex k (k+P) i j) := by
  have hs : TailSlope (potential (fun _ => 1) m 1) := by
    simpa using power_slope hm zero_lt_one zero_lt_one (le_refl (0:ℝ))
  exact fixed_growth (local_ward m) hm zero_lt_one he (fun _ _ => zero_lt_one) hs hp

end UV.SectorPlane.RadialWard
