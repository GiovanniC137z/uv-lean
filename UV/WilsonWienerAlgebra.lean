import UV.WilsonWienerHop
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Absolute matrix Fourier series in the four common Wilson lengths.
Coefficients at coincident frequencies are added before taking the norm. -/

noncomputable section
open UnitAddTorus AddCircle
open scoped Matrix.Norms.L2Operator
namespace UV.WilsonWiener

abbrev Frequency := Fin 4 → ℤ
abbrev LengthTorus := UnitAddTorus (Fin 4)
abbrev Symbol := LengthTorus → DiracMatrix

def Represents (B : ℝ) (F : Symbol) : Prop :=
  ∃ a : Frequency → DiracMatrix, Summable (fun q => ‖a q‖) ∧
    (∑' q, ‖a q‖) ≤ B ∧ ∀ x, (∑' q, mFourier q x • a q) = F x

theorem norm_character (q : Frequency) (x : LengthTorus) : ‖mFourier q x‖ = 1 := by
  simp [mFourier,norm_prod,fourier_apply]

private theorem weighted_norm {ι : Type*} (k : ι → Frequency) (a : ι → DiracMatrix)
    (ha : Summable (fun i => ‖a i‖)) (x : LengthTorus) :
    Summable (fun i => ‖mFourier (k i) x • a i‖) := by
  simpa only [norm_smul,norm_character,one_mul] using ha

theorem of_atoms {ι : Type*} (k : ι → Frequency) (a : ι → DiracMatrix)
    {B : ℝ} (ha : Summable (fun i => ‖a i‖)) (hb : (∑' i, ‖a i‖) ≤ B) :
    Represents B (fun x => ∑' i, mFourier (k i) x • a i) := by
  let b := fun q => ∑' i : k ⁻¹' {q}, a i.val
  have mass := ha.hasSum.tsum_fiberwise k
  have bound (q : Frequency) : ‖b q‖ ≤ ∑' i : k ⁻¹' {q}, ‖a i.val‖ :=
    norm_tsum_le_tsum_norm (ha.subtype _)
  have sb := Summable.of_nonneg_of_le (fun q => norm_nonneg (b q)) bound mass.summable
  refine ⟨b,sb,(sb.tsum_le_tsum bound mass.summable).trans (mass.tsum_eq.le.trans hb),?_⟩
  intro x
  have h := ((weighted_norm k a ha x).of_norm.hasSum.tsum_fiberwise k).tsum_eq
  dsimp only
  rw [←h]
  apply tsum_congr
  intro q
  rw [show mFourier q x • b q = ∑' i : k ⁻¹' {q}, mFourier q x • a i.val from
    ((ha.of_norm.subtype _).tsum_const_smul _).symm]
  apply tsum_congr
  intro i
  rw [show k i.val = q from i.property]

theorem Represents.bound {B : ℝ} {F : Symbol} (h : Represents B F) (x : LengthTorus) :
    ‖F x‖ ≤ B := by
  obtain ⟨a,ha,hb,he⟩ := h
  rw [← he x]
  have h := norm_tsum_le_tsum_norm (weighted_norm id a ha x)
  simpa only [id_eq,norm_smul,norm_character,one_mul] using h.trans
    (show (∑' q, ‖mFourier (id q) x • a q‖) ≤ B by simpa only [id_eq,norm_smul,norm_character,one_mul] using hb)

theorem Represents.weaken {B C : ℝ} {F : Symbol} (h : Represents B F) (hBC : B ≤ C) :
    Represents C F := by
  obtain ⟨a,ha,hb,he⟩ := h
  exact ⟨a,ha,hb.trans hBC,he⟩

theorem Represents.scale {B : ℝ} {F : Symbol} (h : Represents B F) (z : ℂ) :
    Represents (‖z‖*B) (fun x => z • F x) := by
  obtain ⟨a,ha,hb,he⟩ := h
  refine ⟨fun q => z • a q,by simpa only [norm_smul] using ha.mul_left ‖z‖,?_,?_⟩
  · simp_rw [norm_smul]
    rw [ha.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · intro x
    dsimp only
    rw [←he x]
    have hs : Summable (fun q => mFourier q x • a q) := (weighted_norm id a ha x).of_norm
    rw [←hs.tsum_const_smul]
    exact tsum_congr (fun q => smul_comm _ _ _)

theorem represents_one : Represents 1 (fun _ => 1) := by
  classical
  refine ⟨fun q => if q=0 then 1 else 0,?_,?_,?_⟩
  · simpa only [apply_ite norm,norm_one,norm_zero] using (hasSum_ite_eq (0:Frequency) (1:ℝ)).summable
  · simp [apply_ite norm]
  · intro x
    rw [tsum_eq_single 0 (fun q hq => by simp [hq])]
    simp [mFourier_zero]

theorem Represents.product {B D : ℝ} {F G : Symbol} (hf : Represents B F) (hg : Represents D G) :
    Represents (B*D) (fun x => F x * G x) := by
  obtain ⟨a,ha,hb,he⟩ := hf
  obtain ⟨b,hb',hd,he'⟩ := hg
  let k := fun p : Frequency × Frequency => p.1+p.2
  let c := fun p : Frequency × Frequency => a p.1*b p.2
  have hmajor := ha.mul_of_nonneg hb' (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have budget : (∑' p, ‖c p‖) ≤ B*D := by
    apply ((ha.mul_norm hb').tsum_le_tsum (fun p => norm_mul_le _ _) hmajor).trans
    rw [hmajor.tsum_prod]
    simp_rw [hb'.tsum_mul_left, ha.tsum_mul_right]
    exact mul_le_mul hb hd (tsum_nonneg (fun _ => norm_nonneg _))
      ((tsum_nonneg (fun _ => norm_nonneg _)).trans hb)
  convert of_atoms k c (ha.mul_norm hb') budget using 1
  funext x
  have h1 : Summable (fun q => ‖mFourier q x • a q‖) := weighted_norm id a ha x
  have h2 : Summable (fun q => ‖mFourier q x • b q‖) := weighted_norm id b hb' x
  rw [←he x,←he' x,tsum_mul_tsum_of_summable_norm h1 h2]
  apply tsum_congr
  intro p
  simp only [k,c,mFourier_add,smul_mul_smul_comm]

theorem Represents.powers {B : ℝ} {F : Symbol} (hf : Represents B F) (n : ℕ) :
    Represents (B^n) (fun x => F x ^ n) := by
  induction n with
  | zero => simpa using represents_one
  | succ n ih => simpa only [pow_succ] using ih.product hf

/-- An absolutely summable series of coefficient budgets bounds the
full series, even when its frequency supports overlap. -/
theorem represents_series {ι : Type*} {B : ι → ℝ} {F : ι → Symbol} (hf : ∀ n, Represents (B n) (F n))
    (hs : Summable B) : Represents (∑' n, B n) (fun x => ∑' n, F n x) := by
  choose a ha hb he using hf
  let c := fun p : ι × Frequency => a p.1 p.2
  let k := fun p : ι × Frequency => p.2
  have hn := Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun q => norm_nonneg (a n q))) hb hs
  have hprod : Summable (fun p => ‖c p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨ha,hn⟩
  have budget : (∑' p, ‖c p‖) ≤ ∑' n, B n := by
    rw [hprod.tsum_prod]
    exact hn.tsum_le_tsum hb hs
  convert of_atoms k c hprod budget using 1
  funext x
  rw [((weighted_norm k c hprod x).of_norm).tsum_prod]
  exact tsum_congr (fun n => (he n x).symm)

end UV.WilsonWiener
