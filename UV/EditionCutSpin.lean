import UV.EditionCutLink

/-! The exact on-shell, shifted two-body spin sum. Work on the one
sector plane with the orientation of its unit GT axis held fixed.
ω is the positive per-particle geo-momentum magnitude. -/
noncomputable section
namespace UV.EditionCut
open MeasureTheory Set Real Metric Filter EditionMass PauliCut Matrix
open scoped Topology Matrix
variable {n : ℕ} (b : Axes n) (L m : ℝ)

def k (U v : ℝ) (i : Fin 3) := mark b L (twNorm m U) (√(U-v)) i

def w (U v : ℝ) (i : Fin 3) :=
  let x := twNorm m v/twNorm m U
  let g := (m/twNorm m v)*k b L m U v i
  let d := (√v/twNorm m v)*k b L m U v i
  if i=2 then (x+g)^2 + speed x^2 * d^2 else (1+x*g)^2

def rotation (m v : ℝ) :=
  chiral (large (m/twNorm m v)) (small (m/twNorm m v))

def amp (U v : ℝ) (i : Fin 3) :=
  let x := twNorm m v/twNorm m U
  row (large x) (small x) ((rotation m v)ᴴ *
     (alphaMatrix i + (k b L m U v i : ℂ) • spaceMatrix i) * rotation m v)

def rho (U v : ℝ) :=
  speed (twNorm m v/twNorm m U) * (∑ i : Fin 3, intensity (amp b L m U v i)) / (24*π^2)

def scale (z : ℝ × ℝ) := (∑ i : Fin 3, w b L m z.1 z.2 i)/(24*π^2*twNorm m z.1)

variable {L m} {a U v : ℝ}

theorem spin (hm : 0 < m) (hv : 0 ≤ v) (h : v ≤ U) (i : Fin 3) :
    intensity (amp b L m U v i) = w b L m U v i := by
  let x := twNorm m v/twNorm m U
  have hm' := hv.trans h
  have hM : 0 < twNorm m v := by unfold twNorm; positivity
  have hω : 0 < twNorm m U := by unfold twNorm; positivity
  have hx : 0 ≤ x := div_nonneg hM.le hω.le
  have hx' : x ≤ 1 := (div_le_one hω).mpr (Real.sqrt_le_sqrt (by linarith))
  have H : (twNorm m v)^2 = m^2 + (√v)^2 := by
    rw [sq_sqrt hv]; exact sq_sqrt (by positivity)
  obtain ⟨_,_,ha,hs⟩ := mass_rotation hm hM (sqrt_nonneg _) H i
  let g := (m/twNorm m v)*k b L m U v i
  let d := (√v/twNorm m v)*k b L m U v i
  have ha' : (rotation m v)ᴴ * (alphaMatrix i+(k b L m U v i:ℂ) • spaceMatrix i) *
      rotation m v = current i 1 g (Complex.I*(d:ℂ)) := by
    unfold rotation
    rw [Matrix.mul_add,Matrix.add_mul,ha,Matrix.mul_smul,Matrix.smul_mul,hs]
    simp only [current,g,d,one_smul,smul_add,smul_smul,Complex.ofReal_mul,Complex.ofReal_div]
    match_scalars <;> ring
  dsimp only [amp]
  rw [ha',resolved_current hx hx',orthogonal_intensities]
  change _ = if i=2 then (x+g)^2+speed x^2*d^2 else (1+x*g)^2
  split_ifs <;> simp [Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_I,
    ←Complex.ofReal_add,←Complex.ofReal_mul,←Complex.ofReal_one] <;> ring

theorem mass_cont (m : ℝ) : Continuous (twNorm m) := by unfold twNorm; fun_prop

theorem prefactor_cont (hm : 0 < m) (ha : 0 ≤ a) {c : ℝ} (hc : 0 ≤ c) :
    ContinuousAt (scale b L m) (a,c) := by
  have hp : 0 < twNorm m a := by unfold twNorm; positivity
  have hp' : 0 < twNorm m c := by unfold twNorm; positivity
  have ha₁ : ContinuousAt (fun z : ℝ × ℝ => twNorm m z.1) (a,c) :=
    ((mass_cont m).comp continuous_fst).continuousAt
  have ha₂ : ContinuousAt (fun z : ℝ × ℝ => twNorm m z.2) (a,c) :=
    ((mass_cont m).comp continuous_snd).continuousAt
  have hk (i : Fin 3) : ContinuousAt (fun z : ℝ × ℝ => k b L m z.1 z.2 i) (a,c) :=
    ((mark_cont b L i).comp (((mass_cont m).comp continuous_fst).prodMk
      ((continuous_fst.sub continuous_snd).sqrt))).continuousAt
  unfold scale
  apply ContinuousAt.div _ (continuousAt_const.mul ha₁) (by dsimp; positivity)
  have hw (i : Fin 3) : ContinuousAt (fun z : ℝ × ℝ => w b L m z.1 z.2 i) (a,c) := by
    unfold w speed
    dsimp only
    split_ifs <;> fun_prop (disch := first | exact hp.ne' | exact hp'.ne')
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact (hw _).add ((hw _).add (hw _))

def rest (b : Axes n) (L m a : ℝ) :=
  (1 + m/twNorm m a * spinMark L (twNorm m a) (b.slot 0) (b.slot 1))^2 / (8*π^2*twNorm m a)

theorem at_rest (hm : 0 < m) (ha : 0 ≤ a) :
    scale b L m (a,a) = rest b L m a := by
  have hp : 0 < twNorm m a := by unfold twNorm; positivity
  simp [scale,rest,w,k,mark_rest,speed,div_self hp.ne']
  ring

theorem normalized (hm : 0 < m) (hv : 0 ≤ v) (h : v ≤ U) :
    rho b L m U v = √(U-v) * scale b L m (U,v) := by
  have hm' := hv.trans h
  have hM : 0 < twNorm m U := by unfold twNorm; positivity
  have e : speed (twNorm m v/twNorm m U) = √(U-v)/twNorm m U := by
    rw [speed,div_pow,←div_self (pow_ne_zero 2 hM.ne'),←sub_div]
    rw [show twNorm m U ^ 2 - twNorm m v ^ 2 = U-v by
      unfold twNorm; rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]; ring,
      sqrt_div (sub_nonneg.mpr h),sqrt_sq hM.le]
  simp only [rho,e,spin b hm hv h,scale]
  ring

theorem uniform (hm : 0 < m) (ha : 0 ≤ a) {ε : ℝ} (hε : 0<ε) :
    ∃ δ > 0, ∀ U ∈ Ico a (a+δ), ∀ v ∈ Icc a U,
      |rho b L m U v - rest b L m a * √(U-v)| ≤ ε * √(U-v) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp (prefactor_cont b (L:=L) hm ha ha) ε hε
  refine ⟨δ,hδ,?_⟩
  intro U hU v hv
  have hh : dist (U,v) (a,a) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
    dsimp only; constructor <;> constructor <;> linarith [hU.1,hU.2,hv.1,hv.2]
  have he := hb hh
  rw [Real.dist_eq,at_rest b hm ha] at he
  rw [normalized b hm (ha.trans hv.1) hv.2,mul_comm (√(U-v)),←sub_mul,abs_mul,
    abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right he.le (sqrt_nonneg _)

theorem rest_zero (hm : 0 < m) :
    rest b L m 0 = (1 + spinMark L m (b.slot 0) (b.slot 1))^2 / (8*π^2*m) := by
  simp [rest,twNorm,sqrt_sq hm.le,div_self hm.ne']

theorem rest_pos (hm : 0 < m) (hL : 0 < L) (ha : 0 ≤ a) : 0 < rest b L m a := by
  have hp : 0 < twNorm m a := by unfold twNorm; positivity
  have hs := spinMark_pos hL hp (b.slot 0) (b.slot 1)
  unfold rest
  positivity

end UV.EditionCut
