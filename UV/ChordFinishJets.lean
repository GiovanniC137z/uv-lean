import UV.RelativeChordConstantNuclear
import UV.RelativeChordDeterminantLimit

/-! Uniform polynomial control of displacement derivatives. The index retains
the base point, the unit direction and, inside the chord, its affine parameter. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open Set Real MeasureTheory Filter UV.HeatLinkMarks UV.FurtherCurvatureShell UV.SectorPlane
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {I : Type} [TopologicalSpace I] {u : I → V}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Poly (f : I → V → E) :=
  Continuous (Function.uncurry f) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ i z, ‖f i z‖ ≤ C*(1+‖z‖)^p

def Along (u : I → V) (f g : I → V → E) :=
  ∀ i z (s : ℝ), HasDerivAt (fun t : ℝ => f i (z+t • u i)) (g i (z+s • u i)) s

def Jet (u : I → V) (f : I → V → E) : ℕ → Prop
  | 0 => Poly f
  | n+1 => Poly f ∧ ∃ g, Along u f g ∧ Jet u g n

variable {f g : I → V → E} {n : ℕ}

theorem Jet.poly (h : Jet u f n) : Poly f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Jet.lower (h : Jet u f (n+1)) : Jet u f n := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨a,g,b,c⟩ := h
    exact ⟨a,g,b,ih c⟩

omit [NormedSpace ℝ E] in
theorem Poly.add (a : Poly f) (b : Poly g) : Poly (fun i z => f i z + g i z) := by
  obtain ⟨ca,C,hC,p,h⟩ := a
  obtain ⟨cb,D,hD,q,k⟩ := b
  refine ⟨ca.add cb,C+D,by positivity,p+q,fun i z => (norm_add_le ..).trans ?_⟩
  rw [add_mul]
  have ho : 1 ≤ 1+‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact add_le_add ((h i z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ho (Nat.le_add_right p q)) hC)) ((k i z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ho (Nat.le_add_left q p)) hD))

theorem Jet.add (a : Jet u f n) (b : Jet u g n) : Jet u (fun i z => f i z + g i z) n := by
  induction n generalizing f g with
  | zero => exact a.poly.add b.poly
  | succ n ih =>
    obtain ⟨h,F,hF,hf⟩ := a
    obtain ⟨k,G,hG,hg⟩ := b
    exact ⟨h.add k,_,fun i z s => (hF i z s).add (hG i z s),ih hf hg⟩

theorem Poly.map (a : Poly f) (B : E →L[ℝ] F) : Poly (fun i z => B (f i z)) := by
  obtain ⟨ca,C,hC,p,h⟩ := a
  refine ⟨B.continuous.comp ca,‖B‖*C,by positivity,p,fun i z => (B.le_opNorm _).trans ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h i z) (norm_nonneg _)

theorem Jet.map (a : Jet u f n) (B : E →L[ℝ] F) : Jet u (fun i z => B (f i z)) n := by
  induction n generalizing f with
  | zero => exact a.poly.map B
  | succ n ih =>
    obtain ⟨h,g,d,hg⟩ := a
    exact ⟨h.map B,fun i z => B (g i z),fun i z s => B.hasFDerivAt.comp_hasDerivAt s (d i z s),ih hg⟩

theorem Poly.ap {b : I → V → E →L[ℝ] F} (a : Poly b) (c : Poly f) :
    Poly (fun i z => b i z (f i z)) := by
  obtain ⟨ca,C,hC,p,h⟩ := a
  obtain ⟨cb,D,hD,q,k⟩ := c
  refine ⟨ca.clm_apply cb,C*D,by positivity,p+q,fun i z => ((b i z).le_opNorm _).trans ?_⟩
  rw [pow_add]
  exact (mul_le_mul (h i z) (k i z) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem Jet.ap {b : I → V → E →L[ℝ] F} (a : Jet u b n) (c : Jet u f n) :
    Jet u (fun i z => b i z (f i z)) n := by
  induction n generalizing b f with
  | zero => exact a.poly.ap c.poly
  | succ n ih =>
    have al := a.lower
    have cl := c.lower
    obtain ⟨h,F,hF,hf⟩ := a
    obtain ⟨k,G,hG,hg⟩ := c
    exact ⟨h.ap k,_,fun i z s => (hF i z s).clm_apply (hG i z s),(ih hf cl).add (ih al hg)⟩

theorem Jet.mul {a b : I → V → ℂ} (h : Jet u a n) (k : Jet u b n) :
    Jet u (fun i z => a i z * b i z) n := (h.map (ContinuousLinearMap.mul ℝ ℂ)).ap k

theorem independent (u : I → V) (n : ℕ) {v : I → E} (cv : Continuous v)
    {C : ℝ} (hC : 0≤C) (hv : ∀ i, ‖v i‖ ≤ C) : Jet u (fun i _ => v i) n := by
  have base : Poly (fun i (_ : V) => v i) := ⟨cv.comp continuous_fst,C,hC,0,by simpa using hv⟩
  induction n generalizing v C with
  | zero => exact base
  | succ n ih =>
    refine ⟨base,fun _ _ => 0,fun i _ s => hasDerivAt_const s _,?_⟩
    apply ih continuous_const (le_refl 0) (by simp)
    exact ⟨continuous_const,0,le_refl _,0,by simp⟩

theorem fixed (u : I → V) (n : ℕ) (v : E) : Jet u (fun _ _ => v) n :=
  independent u n continuous_const (norm_nonneg v) (fun _ => le_rfl)

theorem velocity (z d : V) (s : ℝ) :
    HasDerivAt (fun t : ℝ => z+t • d) d s := by
  simpa using ((hasDerivAt_id' s).smul_const d).const_add z

theorem disp (n : ℕ) (cu : Continuous u) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Jet u (fun _ z => z) n := by
  have base : Poly (fun (_ : I) (z : V) => z) :=
    ⟨continuous_snd,1,by norm_num,1,fun i z => by simp⟩
  cases n with
  | zero => exact base
  | succ n => exact ⟨base,_,fun i z s => velocity z (u i) s,independent u n cu zero_le_one hu⟩

theorem Jet.cexp {a : I → V → ℂ} (h : Jet u a n) (h0 : ∀ i z, (a i z).re = 0) :
    Jet u (fun i z => Complex.exp (a i z)) n := by
  have base : Poly (fun i z => Complex.exp (a i z)) :=
    ⟨h.poly.1.cexp,1,zero_le_one,0,fun i z => by simp [Complex.norm_exp,h0]⟩
  induction n with
  | zero => exact base
  | succ n ih =>
    have hl := ih h.lower
    obtain ⟨_,g,d,hg⟩ := h
    exact ⟨base,_,fun i z s => (d i z s).cexp, hl.mul hg⟩

end UV.RelativeSoft.Chord
