import UV.WilsonWienerPreparation
import UV.ContinueWilsonMarkCharacters

/-! Each Fourier mark on a signed Wilson segment has a length-algebra
budget of order (1+n²)⁻¹/². At zero transfer the mark is the signed
physical length. Both cases use the same period torus. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus AddCircle
open scoped Matrix.Norms.L2Operator

def markScale (n : ℤ) := (√(1+(n:ℝ)^2))⁻¹

theorem markScale_pos (n : ℤ) : 0<markScale n := by unfold markScale; positivity

theorem endpoint_cost (n : ℤ) (s b : Bool) : ‖wilsonMarkCoefficient n s b‖ ≤ 2*markScale n := by
  let a := ‖wilsonMarkCoefficient n s b‖
  let t := 1+(n:ℝ)^2
  have pos : 0<t := by dsimp [t]; positivity
  have hd : a^2*t≤2 := (le_div_iff₀ pos).mp (wilson_mark_coefficient_bound n s b)
  have ss : (a*√t)^2≤2 := by rw [mul_pow,sq_sqrt pos.le]; exact hd
  change a≤2*(√t)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (sqrt_pos.mpr pos)]
  nlinarith only [ss,sq_nonneg (a*√t-2)]

def axisMark (L : ℝ → ℝ) (j : Fin 4) (s : Bool) (n : ℤ) (x : LengthTorus) : ℂ :=
  if n=0 then (wilsonHopSign s : ℂ)*(reciprocalOn L (x j):ℝ)
  else ∑ b : Bool,wilsonMarkCoefficient n s b*mFourier (Pi.single j (wilsonMarkFrequency n s b)) x

theorem physical_mark {L : ℝ → ℝ} (hl : ∀ h∈Icc (1:ℝ) 2,L (cos h)=h)
    (j : Fin 4) (s : Bool) (n : ℤ) (h : Chart) (box : h j∈Icc (1:ℝ) 2) :
    axisMark L j s n (lengthPoint h) = wilsonSegmentMark n ((wilsonHopSign s:ℝ)*h j) := by
  by_cases zero : n=0
  · subst n; simp only [axisMark,if_true,reciprocalOn,wave_on_lengthPoint,Complex.exp_ofReal_mul_I_re,
      Int.cast_one,one_mul,hl _ box,wilson_segment_zero,Complex.ofReal_mul,Complex.ofReal_intCast]
  · rw [wilson_segment_characters]; simp only [axisMark,if_neg zero,pow_zero,mul_one,length_axis_character,
      wave_on_lengthPoint,wilsonMarkCharacter,Complex.ofReal_mul,Complex.ofReal_intCast]

theorem smooth_family_budget {ι : Type} [Fintype ι] (F : ι → Symbol) (s : ∀ i,SmoothLength (F i)) :
    ∃ B : ℝ,0≤B ∧ ∀ i,Represents B (F i) := by
  let A := fun i => ∑' q,‖mFourierCoeff (F i) q‖
  have nonneg (i) : 0≤A i := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨∑ i,A i,sum_nonneg (fun i _ => nonneg i),fun i => ?_⟩
  exact ⟨_,(s i).summable,single_le_sum (fun j _ => nonneg j) (mem_univ i),haar_reconstruction (s i).continuous (s i).summable⟩

theorem segment_budget : ∃ (L : ℝ → ℝ) (C : ℝ), ContDiff ℝ (⊤:ℕ∞) L ∧ (∀ t∈Icc (1:ℝ) 2,L (cos t)=t) ∧
    0<C ∧ ∀ j s n,Represents (C*markScale n) (fun x => axisMark L j s n x • (1:DiracMatrix)) := by
  obtain ⟨X,sX,interior,box⟩ := cosine_cut
  let L := fun z => arccos (X z)
  have sl : ContDiff ℝ (⊤:ℕ∞) L := by
    apply contDiff_iff_contDiffAt.mpr; intro t
    obtain ⟨lo,hi⟩ := abs_lt.mp (interior t)
    exact (contDiffAt_arccos lo.ne' hi.ne).comp t sX.contDiffAt
  have e (h : ℝ) (hh : h∈Icc (1:ℝ) 2) : L (cos h)=h := by
    dsimp only [L]; rw [box h hh,arccos_cos (zero_le_one.trans hh.1) (hh.2.trans (by linarith [pi_gt_three]))]
  let F := fun (j : Fin 4) (x : LengthTorus) => realSpin (reciprocalOn L (x j))
  let smooth (j) : SmoothLength (F j) :=
    ⟨fun y => F j (chartPoint y),spin_smul_smooth (Complex.ofRealCLM.contDiff.comp (reciprocal_smooth sl j)) contDiff_const,fun _ => rfl⟩
  obtain ⟨B,hB,window⟩ := smooth_family_budget F smooth
  refine ⟨L,B+4,sl,e,by linarith,fun j s n => ?_⟩
  by_cases zero : n=0
  · subst n
    have norm : ‖(wilsonHopSign s:ℂ)‖=1 := by cases s <;> norm_num [wilsonHopSign]
    have rep := (window j).scale (wilsonHopSign s:ℂ)
    rw [norm,one_mul] at rep
    simp only [axisMark,if_true,mul_smul,markScale,Int.cast_zero,zero_pow (by decide : 2≠0),
      add_zero,sqrt_one,inv_one,mul_one]
    exact rep.weaken (by linarith : B≤B+4)
  · let q := fun b => (Pi.single j (wilsonMarkFrequency n s b) : Frequency)
    let a := wilsonMarkCoefficient n s
    have term (b) := (character_spin (q b)).scale (a b)
    have pair := (term true).add (term false)
    have bd : ‖a true‖*1+‖a false‖*1 ≤ (B+4)*markScale n := by
      have h := mul_nonneg hB (markScale_pos n).le
      nlinarith only [h,endpoint_cost n s true,endpoint_cost n s false,
        show a true=wilsonMarkCoefficient n s true from rfl,show a false=wilsonMarkCoefficient n s false from rfl]
    convert pair.weaken bd using 1
    funext x
    simp only [axisMark,if_neg zero,Fintype.sum_bool,add_smul,smul_smul,q,a]

end UV.WilsonWiener
