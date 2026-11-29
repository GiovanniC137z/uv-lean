import UV.ContinueTwoBandGradedWords
import UV.ContinueTwoBandGradedSchwartz

/-! Joint carrier/spatial derivatives of the arbitrary-strength graded
resolvent. The product rule generates every ordered insertion; each word
retains a gapped resolvent uniformly in the interpolation and translations. -/

noncomputable section

open MeasureTheory Complex Matrix
open scoped SchwartzMap Matrix.Norms.L2Operator Topology

namespace UV.SectorPlane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure RootedHopping (ι : Type*) [Fintype ι] [DecidableEq ι] where
  data : Spatial → GradedHopping ι
  beta : Matrix ι ι ℂ
  symbol : 𝓢(Spatial,Matrix ι ι ℂ)
  grading : ∀ k, (data k).beta = beta
  hopping : ∀ k, (data k).hop = symbol k

abbrev RootMomentum := ℝ × Spatial

def RootedHopping.inverse (H : RootedHopping ι) (m r : ℝ) (x : RootMomentum) : Matrix ι ι ℂ :=
  ((H.data x.2).scale r).resolvent m x.1

/-- Symbols of the form C+λ S(k), including any spatial derivative of a
Schwartz hop and the constant derivative of the carrier term. -/
structure RootedInsertion (ι : Type*) [Fintype ι] [DecidableEq ι] where
  constant : Matrix ι ι ℂ
  spatial : 𝓢(Spatial,Matrix ι ι ℂ)

def RootedInsertion.eval (b : RootedInsertion ι) (r : ℝ) (x : RootMomentum) :=
  b.constant + (r:ℂ) • b.spatial x.2

def RootedInsertion.diff (v : RootMomentum) (b : RootedInsertion ι) : RootedInsertion ι :=
  ⟨0,SchwartzMap.pderivCLM ℝ v.2 b.spatial⟩

def RootedHopping.negativeSymbolDerivative (H : RootedHopping ι) (v : RootMomentum) : RootedInsertion ι :=
  ⟨-((I*(v.1:ℂ)) • (1:Matrix ι ι ℂ)),-(SchwartzMap.pderivCLM ℝ v.2 H.symbol)⟩

private theorem root_spatial_line (x v : RootMomentum) (t : ℝ) :
    HasDerivAt (fun t : ℝ => x.2+t • v.2) v.2 t := by
  simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v.2).const_add x.2

theorem RootedInsertion.derivative (b : RootedInsertion ι) (r : ℝ) (x v : RootMomentum) (t : ℝ) :
    HasDerivAt (fun s : ℝ => b.eval r (x+s • v)) ((b.diff v).eval r (x+t • v)) t := by
  have h := b.spatial.differentiableAt.hasFDerivAt.comp_hasDerivAt t (root_spatial_line x v t)
  simpa only [eval,diff,SchwartzMap.pderivCLM_apply,zero_add,Prod.snd_add,Prod.smul_snd] using
    (h.const_smul (r:ℂ)).const_add b.constant

theorem RootedInsertion.uniform (b : RootedInsertion ι) {r : ℝ} (hr : |r| ≤ 1) (x : RootMomentum) :
    ‖b.eval r x‖ ≤ ‖b.constant‖+SchwartzMap.seminorm ℝ 0 0 b.spatial := by
  apply (norm_add_le _ _).trans
  apply add_le_add_left
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (b.spatial.norm_le_seminorm ℝ x.2)

theorem RootedHopping.inverse_derivative (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (r : ℝ)
    (x v : RootMomentum) (t : ℝ) :
    HasDerivAt (fun s : ℝ => H.inverse m r (x+s • v))
      (H.inverse m r (x+t • v) * (H.negativeSymbolDerivative v).eval r (x+t • v) * H.inverse m r (x+t • v)) t := by
  let S := fun s : ℝ => ((H.data (x+s • v).2).scale r).symbol m (x+s • v).1
  have he (s : ℝ) : S s = (I*((x.1+s*v.1:ℝ):ℂ)) • 1 +
      ((m:ℂ) • H.beta + (r:ℂ) • H.symbol (x.2+s • v.2)) := by
    simp only [S,GradedHopping.symbol,GradedHopping.hamiltonian,GradedHopping.scale,H.grading,H.hopping,
      Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  let L := (I*(v.1:ℂ)) • (1:Matrix ι ι ℂ) + (r:ℂ) • (fderiv ℝ H.symbol (x.2+t • v.2) v.2)
  have hc : HasDerivAt (fun s : ℝ => x.1+s*v.1) v.1 t := by simpa using ((hasDerivAt_id t).mul_const v.1).const_add x.1
  have hs := H.symbol.differentiableAt.hasFDerivAt.comp_hasDerivAt t (root_spatial_line x v t)
  have hS : HasDerivAt S L t := by
    rw [funext he]
    exact (((hc.ofReal_comp.const_mul I).smul_const (1:Matrix ι ι ℂ))).add ((hs.const_smul (r:ℂ)).const_add _)
  have hu := ((H.data (x+t • v).2).scale r).symbol_unit hm (x+t • v).1
  have hInv : HasFDerivAt Ring.inverse _ (S t) := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  have h := hInv.comp_hasDerivAt t hS
  have hneg : (H.negativeSymbolDerivative v).eval r (x+t • v) = -L := by
    simp only [negativeSymbolDerivative,RootedInsertion.eval,SchwartzMap.neg_apply,SchwartzMap.pderivCLM_apply,L,
      Prod.snd_add,Prod.smul_snd,smul_neg,neg_add_rev]
    abel
  rw [hneg]
  simpa [Function.comp_def,S,inverse,GradedHopping.resolvent,Matrix.nonsing_inv_eq_ringInverse,
    ←Ring.inverse_unit hu.unit,hu.unit_spec] using h

inductive RootedInverseWord (ι : Type*) [Fintype ι] [DecidableEq ι] where
  | inverse
  | sum (l r : RootedInverseWord ι)
  | insert (l : RootedInverseWord ι) (b : RootedInsertion ι) (r : RootedInverseWord ι)

def RootedInverseWord.eval (H : RootedHopping ι) (m r : ℝ) (x : RootMomentum) : RootedInverseWord ι → Matrix ι ι ℂ
  | .inverse => H.inverse m r x
  | .sum f g => f.eval H m r x+g.eval H m r x
  | .insert f b g => f.eval H m r x*b.eval r x*g.eval H m r x

def RootedInverseWord.diff (H : RootedHopping ι) (v : RootMomentum) : RootedInverseWord ι → RootedInverseWord ι
  | .inverse => .insert .inverse (H.negativeSymbolDerivative v) .inverse
  | .sum f g => .sum (f.diff H v) (g.diff H v)
  | .insert f b g => .sum (.sum (.insert (f.diff H v) b g) (.insert f (b.diff v) g)) (.insert f b (g.diff H v))

theorem RootedInverseWord.derivative (W : RootedInverseWord ι) (H : RootedHopping ι) {m : ℝ} (hm : 0<m)
    (r : ℝ) (x v : RootMomentum) (t : ℝ) :
    HasDerivAt (fun s : ℝ => W.eval H m r (x+s • v)) ((W.diff H v).eval H m r (x+t • v)) t := by
  induction W with
  | inverse => exact H.inverse_derivative hm r x v t
  | sum f g hf hg => exact hf.add hg
  | insert f b g hf hg =>
    have h := (hf.mul (b.derivative r x v t)).mul hg
    simpa only [diff,eval,add_mul] using h

/-- A constant depending on a finite derivative word, the fixed Schwartz
symbol and mass. The same constant works on the entire interpolation
interval, all real carrier frequencies and all spatial momenta. -/
theorem RootedInverseWord.bound (W : RootedInverseWord ι) (H : RootedHopping ι) {m : ℝ} (hm : 0<m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |r| ≤ 1 → ∀ x : RootMomentum,
      ‖W.eval H m r x‖ ≤ C*twoBandFrequencyBound m x.1 := by
  induction W with
  | inverse => exact ⟨1,zero_le_one,fun r _ x => by simpa only [one_mul] using ((H.data x.2).scale r).resolvent_bound hm x.1⟩
  | sum f g hf hg =>
    obtain ⟨C,hC,hf⟩ := hf
    obtain ⟨D,hD,hg⟩ := hg
    exact ⟨C+D,add_nonneg hC hD,fun r hr x => (norm_add_le _ _).trans ((add_le_add (hf r hr x) (hg r hr x)).trans_eq
      (add_mul C D _).symm)⟩
  | insert f b g hf hg =>
    obtain ⟨C,hC,hf⟩ := hf
    obtain ⟨D,hD,hg⟩ := hg
    let M := ‖b.constant‖+SchwartzMap.seminorm ℝ 0 0 b.spatial
    have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (apply_nonneg _ _)
    refine ⟨C*M*D*m⁻¹,by positivity,fun r hr x => ?_⟩
    let F := twoBandFrequencyBound m x.1
    have hF : 0 ≤ F := by unfold F twoBandFrequencyBound; positivity
    have hFm : F ≤ m⁻¹ := (twoBand_resolvent_bound hm 0 x.1).2
    have hf' : ‖f.eval H m r x‖ ≤ C*m⁻¹ := (hf r hr x).trans (mul_le_mul_of_nonneg_left hFm hC)
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      ((mul_le_mul (mul_le_mul hf' (b.uniform hr x) (norm_nonneg _) (by positivity))
        (hg r hr x) (norm_nonneg _) (by positivity)).trans_eq (by ring))

end UV.SectorPlane
