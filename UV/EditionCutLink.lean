import UV.EditionMass
import UV.PauliCutTwist

/-! Plane-fixed rectangular current. Use orthonormal coordinates adapted
to the outgoing unit direction, with the GT carrier in slot 0 and
the direction of relative spatial momentum in slot 3. -/
noncomputable section
namespace UV.EditionCut
open MeasureTheory Set Real Metric Filter EditionMass
open scoped Topology
variable {n : ℕ}

structure Axes (n : ℕ) where
  slot : Fin 4 ↪ Fin n

def avg (f : Carrier n → ℝ) :=
  (volume.real (ball (0 : Carrier n) 1))⁻¹ * ∫ y in ball (0 : Carrier n) 1, f y

theorem avg_cont {f : ℝ × ℝ → Carrier n → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z => avg (f z)) := by
  let μ := (volume : Measure (Carrier n)).restrict (ball 0 1)
  have h := continuous_parametric_integral_of_continuous (μ:=μ) hf (isCompact_closedBall 0 1)
  have he : μ.restrict (closedBall 0 1) = μ := by
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_eq_right.mpr ball_subset_closedBall]
  simp only [he] at h
  exact continuous_const.mul h

theorem invariance (A : Carrier n ≃ₗᵢ[ℝ] Carrier n) (f : Carrier n → ℝ) :
    avg (fun y => f (A y)) = avg f := by
  have h := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
    ((ball 0 1).indicator f)
  unfold avg
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,← h]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [indicator,mem_ball,dist_zero_right,A.norm_map]

def flip (i : Fin n) : Carrier n ≃ₗᵢ[ℝ] Carrier n :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun j : Fin n => if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem odd (i : Fin n) (f : Carrier n → ℝ)
    (h : ∀ y, f (flip i y) = - f y) : avg f = 0 := by
  have he := invariance (flip i) f
  simp only [h,avg,integral_neg,mul_neg] at he
  unfold avg
  linarith

variable (b : Axes n) (L : ℝ)

def u (i : Fin 4) (y : Carrier n) := L*y (b.slot i)

theorem reflected (i j : Fin 4) (y : Carrier n) :
    u b L j (flip (b.slot i) y) = if j=i then -u b L j y else u b L j y := by
  unfold u flip
  rw [LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  by_cases h : j = i
  · subst j; simp
  · simp [h]

/-- Forward difference of the two endpoint links divided by −2.
C is the real part of the marked link divided by i. -/
def A (ω p : ℝ) (i : Fin 4) :=
  avg (fun y => u b L i y * sinh (ω*u b L 0 y) * cos (p*u b L 3 y))

def C (ω p : ℝ) (i j : Fin 3) :=
  avg (fun y => u b L i.succ y * u b L j.succ y * chord ω (u b L 0 y) * cos (p*u b L 3 y))

theorem cross_A (ω p : ℝ) (i : Fin 3) (φ : ℝ → ℝ) :
    avg (fun y => u b L i.succ y * sinh (ω*u b L 0 y) * φ (p*u b L 3 y)) = 0 := by
  apply odd (b.slot 0)
  intro y
  simp [reflected]

theorem cross_C (ω p : ℝ) (i j : Fin 3) (h : i ≠ j) (φ : ℝ → ℝ) :
    avg (fun y => u b L i.succ y * u b L j.succ y * chord ω (u b L 0 y) * φ (p*u b L 3 y)) = 0 := by
  by_cases e : 3 = i.succ
  · have h' : (3 : Fin 4) ≠ j.succ := by rw [e]; simp [h]
    apply odd (b.slot j.succ)
    intro y
    simp [reflected,h,h',Ne.symm (Fin.succ_ne_zero j)]
  · apply odd (b.slot i.succ)
    intro y
    simp [reflected,h.symm,e,Ne.symm (Fin.succ_ne_zero i)]

theorem sine (ω p : ℝ) (i : Fin 3) :
    avg (fun y => u b L 0 y * sinh (ω*u b L 0 y) * sin (p*u b L 3 y)) = 0 ∧
    avg (fun y => u b L i.succ y * u b L i.succ y * chord ω (u b L 0 y) * sin (p*u b L 3 y)) = 0 := by
  constructor
  · apply odd (b.slot 3)
    intro y
    simp [reflected]
  · apply odd (b.slot 3)
    intro y
    by_cases e : i.succ = (3:Fin 4) <;> simp [reflected,e]

def mark (ω p : ℝ) (j : Fin 3) := (L^3)⁻¹ * A b L ω p 0 * C b L ω p j j

theorem mark_cont (i : Fin 3) : Continuous (fun z : ℝ × ℝ => mark b L z.1 z.2 i) := by
  have ch : Continuous (fun p : (ℝ × ℝ) × Carrier n => chord p.1.1 (L*p.2 (b.slot 0))) := by
    unfold chord
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  unfold mark A C
  apply Continuous.mul
  · apply continuous_const.mul
    apply avg_cont
    unfold Function.uncurry u
    fun_prop
  · apply avg_cont
    unfold Function.uncurry u
    apply Continuous.mul
    · apply Continuous.mul
      · fun_prop
      · exact ch
    · fun_prop

theorem mark_rest (ω : ℝ) (i : Fin 3) :
    mark b L ω 0 i = spinMark L ω (b.slot 0) (b.slot 1) := by
  let s := Equiv.swap (b.slot i.succ) (b.slot 1)
  let H : Carrier n ≃ₗᵢ[ℝ] Carrier n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s
  have he : ∀ y, H y (b.slot i.succ)=y (b.slot 1) := by
    intro y; rw [show H y (b.slot i.succ)=y (s (b.slot i.succ)) by rfl,show s = Equiv.swap (b.slot i.succ) (b.slot 1) from rfl,Equiv.swap_apply_left]
  have h0 : ∀ y, H y (b.slot 0)=y (b.slot 0) := by
    intro y
    rw [show H y (b.slot 0)=y (s (b.slot 0)) by rfl,show s = Equiv.swap (b.slot i.succ) (b.slot 1) from rfl,Equiv.swap_apply_of_ne_of_ne]
    · simp [Ne.symm (Fin.succ_ne_zero i)]
    · simp
  unfold mark C
  rw [←invariance H]
  simp [A,avg,u,spinMark,mean,he,h0,sq]

end UV.EditionCut
