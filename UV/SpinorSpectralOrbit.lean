import UV.SpinorSpectralTransfer
import UV.VariationFinishRoot

/-! On the orbit k+nq the logarithm can be unbounded. Use input coordinates
weighted by 1+|k+nq|² and ordinary output coordinates. This makes both
cosine shifts and the map between the two spaces bounded. -/

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Filter Real BoundedContinuousFunction
open scoped Topology
abbrev SeqSpace := ℤ →ᵇ ℂ
abbrev Morph := SeqSpace →L[ℝ] SeqSpace
def mode (k q : DiracMomentum) (n : ℤ) := k+n • q
def w (k q : DiracMomentum) (n : ℤ) : ℝ := 1 + ‖mode k q n‖^2

theorem w_pos (k q : DiracMomentum) (n : ℤ) : 0 < w k q n := by unfold w; positivity

theorem w_ratio (k q : DiracMomentum) (j n : ℤ) :
    w k q n/w k q (n+j) ≤ 2 + 2*‖j • q‖^2 := by
  rw [div_le_iff₀ (w_pos _ _ _)]
  have V : mode k q n = mode k q (n+j)-j • q := by simp [mode,add_smul,←add_assoc]
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (mode k q (n+j)) (j • q)) 2)
  rw [←V] at h
  unfold w
  nlinarith [sq_nonneg (‖mode k q (n+j)‖-‖j • q‖),sq_nonneg ‖mode k q (n+j)‖,
    mul_nonneg (sq_nonneg ‖mode k q (n+j)‖) (sq_nonneg ‖j • q‖)]

theorem mode_top (k : DiracMomentum) {q : DiracMomentum} (hq : q ≠ 0) :
    Tendsto (fun n => ‖mode k q n‖^2) cofinite atTop := by
  refine (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp ?_
  have h : Tendsto (fun n : ℤ => ‖n‖) cofinite atTop := by
    rw [←cocompact_eq_cofinite ℤ]; exact tendsto_norm_cocompact_atTop
  have g := tendsto_atTop_add_const_right _ (-‖k‖) (h.atTop_mul_const (norm_pos_iff.mpr hq))
  refine tendsto_atTop_mono (fun n => ?_) g
  simpa only [norm_zsmul ℝ,Int.norm_cast_real,norm_neg,neg_neg,add_comm,sub_eq_add_neg,
    mode] using norm_sub_norm_le (n • q) (-k)

theorem Data.log_ratio {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ} (D : Data μ a)
    {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Tendsto (fun x => (2*weight μ a b x+c)/(1+x)) atTop (𝓝 0) := by
  have l := (D.asymptotic.log (pow_ne_zero _ D.mass.ne')).div_atTop tendsto_id
  have h := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.sub l).add
    ((tendsto_const_nhds (x:=log (g μ a b))).div_atTop tendsto_id)).const_mul 2
  have hl := (h.add ((tendsto_const_nhds (x:=c)).div_atTop tendsto_id)).mul (ratio 1)
  norm_num at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [log_mul hx.ne' (D.g_pos hx).ne',weight,log_div (D.g_pos hx).ne' (D.g_pos hb).ne']
  field_simp
  ring

theorem Data.orbit_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ} (D : Data μ a)
    {b : ℝ} (hb : 0 < b) (c : ℝ) (k : DiracMomentum) {q : DiracMomentum} (hq : q ≠ 0) :
    BddAbove (range (fun n => ‖symbol (weight μ a b) c (mode k q n)/w k q n‖)) :=
  ((D.log_ratio hb c).comp (mode_top k hq)).norm.bddAbove_range_of_cofinite

def shift (j : ℤ) (A : SeqSpace) : Morph :=
  LinearMap.mkContinuous
    { toFun := fun v => A * v.compContinuous ⟨(·+j),continuous_of_discreteTopology⟩
      map_add' := by intro x y; ext n; change A n*(x (n+j)+y (n+j)) = _; exact mul_add _ _ _
      map_smul' := by
        intro r x
        ext n
        change A n*(r • x (n+j)) = r • (A n*x (n+j))
        rw [mul_smul_comm] }
    ‖A‖ (by
      intro v
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro n
      change ‖A n*v (n+j)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (A.norm_coe_le_norm n) (v.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

def transport (k q : DiracMomentum) (j : ℤ) : SeqSpace :=
  ofNormedAddCommGroup (fun n => ↑(w k q n/w k q (n+j))) continuous_of_discreteTopology
    (2+2*‖j • q‖^2) (fun n => by
      rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (w_pos _ _ _).le (w_pos _ _ _).le)]
      exact w_ratio _ _ _ _)

def plain (e : ℝ) : Morph :=
  ((Complex.I*e/2 : ℂ) • (shift 1 1 + shift (-1) 1))

def lifted (e : ℝ) (k q : DiracMomentum) : Morph :=
  ((Complex.I*e/2 : ℂ) • (shift 1 (transport k q 1)+shift (-1) (transport k q (-1))))

theorem plain_apply (e : ℝ) (v : SeqSpace) (n : ℤ) :
    plain e v n = Complex.I*e/2*(v (n+1)+v (n-1)) := by
  change Complex.I*(e:ℂ)/2*(1*v (n+1)+1*v (n+ -1)) = _
  simp [sub_eq_add_neg]

theorem lifted_apply (e : ℝ) (k q : DiracMomentum) (v : SeqSpace) (n : ℤ) :
    lifted e k q v n = Complex.I*e/2*((w k q n:ℂ)/w k q (n+1)*v (n+1) +
      (w k q n:ℂ)/w k q (n-1)*v (n-1)) := by
  change Complex.I*(e:ℂ)/2*(↑(w k q n/w k q (n+1))*v (n+1)+↑(w k q n/w k q (n+ -1))*v (n+ -1)) = _
  simp [sub_eq_add_neg]

end UV.SpinorSpectral
