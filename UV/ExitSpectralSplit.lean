import UV.ExitLogSplit

/-! Simultaneous functional calculus on the finite positive test. P may be the spectral projectors of any multiplicities. -/
noncomputable section
open Real MeasureTheory Set
namespace UV.HarmonicExit
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def spectral (levels : ι → ℝ) (P : ι → E) (f : ℝ → ℝ) := ∑ i, f (levels i) • P i

theorem spectral_split {a : ℝ} (ha : 0<a) (levels : ι → ℝ) (P : ι → E)
    (hpos : ∀ i,0<levels i) :
    let G := fun v => (2*a^2/v^3) • spectral levels P (fun z => log (z+v))
    IntegrableOn G (Ioi a) ∧
      spectral levels P (twicePhi a) = -spectral levels P log + ∫ v in Ioi a,G v := by
  intro G
  let F := fun i v => (exitDensity a v*log (levels i+v)) • P i
  have hg : G=fun v => ∑ i,F i v := by
    funext v
    simp [G,F,spectral,Finset.smul_sum,smul_smul,exitDensity]
  have hi (i) : IntegrableOn (F i) (Ioi a) := (split_log ha (hpos i)).1.smul_const (P i)
  rw [hg]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i),spectral,spectral,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [F]
  rw [(split_log ha (hpos i)).2,add_smul,neg_smul,integral_smul_const]

end UV.HarmonicExit
