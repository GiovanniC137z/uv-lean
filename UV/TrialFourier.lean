import UV.TrialProfile
import UV.TrialLaplacian

/-! Free connection and one Fourier insertion on a finite list of
momenta. Each mode carries all four Dirac components. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Matrix.Norms.Operator RealInnerProductSpace
namespace UV.SectorPlane.Trial

abbrev Index (ι : Type*) := ι × Fin 4
abbrev Modes (ι : Type*) := Matrix (Index ι) (Index ι) ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def freq (p : ι → DiracMomentum) (i : Index ι) : ℂ := (‖p i.1‖^2 : ℝ)
def free (p : ι → DiracMomentum) : Slots (Modes ι) :=
  fun μ => Matrix.diagonal fun i => Complex.I * (p i.1 μ:ℂ)
def spin (ι : Type*) [DecidableEq ι] : Slots (Modes ι) :=
  fun μ => Matrix.of fun i j => if i.1 = j.1 then euclideanGamma μ i.2 j.2 else 0
def field (ν : Fin 4) (V : Matrix ι ι ℂ) : Slots (Modes ι) :=
  fun μ => if μ = ν then Matrix.of fun i j => if i.2 = j.2 then V i.1 j.1 else 0 else 0

variable (p : ι → DiracMomentum) (e m : ℝ) (ν : Fin 4) (V : Matrix ι ι ℂ)

theorem lap_free : lap (free p) = Matrix.diagonal (freq p) := by
  ext ⟨i,b⟩ ⟨j,d⟩
  rw [lap,Matrix.neg_apply,Matrix.sum_apply]
  by_cases h : (i,b) = (j,d)
  · cases Prod.mk.inj h with
    | intro hi hb =>
      subst j d
      simp only [free,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,freq]
      simp only [←sq,mul_pow,
        Complex.I_sq,neg_one_mul,Finset.sum_neg_distrib,neg_neg]
      rw [EuclideanSpace.norm_sq_eq]
      simp
  · simp [free,h]

theorem bare_free (i j : ι) (b d : Fin 4) :
    bare (spin ι) m (free p) (i,b) (j,d) =
      if i=j then freeDiracSymbol m (p i) b d else 0 := by
  simp only [bare,slash,spin,free,Matrix.add_apply,Matrix.sum_apply,Matrix.mul_diagonal,
    Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Prod.mk.injEq,
    freeDiracSymbol,diracSlash,Finset.mul_sum]
  by_cases h : i=j
  · subst j
    simp
    apply Finset.sum_congr rfl
    intro μ _
    ring
  · simp [h]

theorem lap_mark (i j : ι) (b d : Fin 4) :
    mixed (insertion e (field ν V)) (free p) (i,b) (j,d) =
      if b=d then (e:ℂ) * ((p i ν:ℂ)+p j ν) * V i j else 0 := by
  unfold mixed
  rw [Matrix.neg_apply,Matrix.sum_apply,Finset.sum_eq_single ν]
  · simp only [insertion,field,ite_true,free,Matrix.add_apply,Matrix.mul_diagonal,
      Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
    by_cases h : b=d
    · rw [if_pos h,if_pos h]
      linear_combination -(e:ℂ)*((p i ν:ℂ)+p j ν)*V i j * Complex.I_sq
    · simp [h]
  · intro μ _ h
    simp [insertion,field,h]
  · simp

theorem slash_mark (i j : ι) (b d : Fin 4) :
    slash (spin ι) (insertion e (field ν V)) (i,b) (j,d) =
      (e:ℂ) * V i j * (Complex.I * euclideanGamma ν b d) := by
  rw [slash,Matrix.sum_apply,Finset.sum_eq_single ν]
  · simp [insertion,field,spin,Matrix.mul_apply,Fintype.sum_prod_type,
      mul_ite,ite_mul]
    ring
  · intro μ _ h
    simp [insertion,field,h]
  · simp

end UV.SectorPlane.Trial
