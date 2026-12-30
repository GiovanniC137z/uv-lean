import UV.PairPlaneMixedJets

/-! For every linear observation of a Fourier row, derive the square-free recurrence from an actual polynomial in the source amplitudes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def Represents (F : Amplitude n → SpinRow) (J : Family n) : Prop :=
  ∀ φ : SpinRow →ₗ[ℂ] ℂ, ∃ p : Poly n,
    (∀ z, MvPolynomial.eval z p = φ (F z)) ∧
    ∀ S, MvPolynomial.coeff (power S) p = φ (J S)

theorem represents_one (n : ℕ) : Represents (fun _ => 1) (seed n) := by
  intro φ
  refine ⟨MvPolynomial.C (φ 1),fun _ => MvPolynomial.eval_C _,?_⟩
  intro S
  simp only [MvPolynomial.coeff_C,power_zero,seed]
  split_ifs <;> simp

variable {F G : Amplitude n → SpinRow} {J K : Family n}

theorem Represents.map (h : Represents F J) (A : Op) :
    Represents (fun z => A (F z)) (fun S => A (J S)) :=
  fun φ => h (φ.comp A)

theorem Represents.sub (h : Represents F J) (g : Represents G K) :
    Represents (fun z => F z - G z) (fun S => J S - K S) := by
  intro φ
  obtain ⟨p,hp,hq⟩ := h φ
  obtain ⟨q,hg,hu⟩ := g φ
  refine ⟨p-q,?_,?_⟩
  · intro z
    rw [map_sub,hp,hg,map_sub]
  · intro S
    rw [MvPolynomial.coeff_sub,hq,hu,map_sub]

theorem Represents.insert (h : Represents F J) (P : Modes n) :
    Represents (fun z => applied P z (F z)) (act P J) := by
  intro φ
  obtain ⟨p,hp,hc⟩ := h (φ.comp kinetic)
  choose q hq hd using fun i => h (φ.comp (P i))
  refine ⟨p + ∑ i, MvPolynomial.X i * q i,?_,?_⟩
  · intro z
    dsimp only [applied]
    rw [map_add,hp,map_sum,map_add,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,MvPolynomial.eval_X,hq,map_smul,smul_eq_mul]
    rfl
  · intro S
    rw [MvPolynomial.coeff_add,hc,MvPolynomial.coeff_sum,act,map_add,map_sum]
    simp_rw [power_X,hd]
    rw [← Finset.sum_filter]
    simp

theorem represents_propagation (P : Modes n) (j : ℕ) (u : Fin (j+1) → ℝ) :
    Represents (fun z => propagation P z j u) (evolution P j u) := by
  induction j with
  | zero =>
    simp only [propagation,evolution]
    exact (represents_one n).map _
  | succ j ih =>
    simp only [propagation,evolution]
    have h := ih (Fin.tail u)
    exact (((h.insert P).insert P).sub (h.map laplace)).map _

end UV.PairPlane.Rooted
