import UV.WilsonWienerInverse

/-! Uniform length Fourier control of the physical Wilson inverse on
the high-momentum modes, on a common four-torus of period 2π. -/

noncomputable section
open Real Set UnitAddTorus AddCircle
open scoped Matrix.Norms.L2Operator
namespace UV.WilsonWiener

def lengthPoint (h : Fin 4 → ℝ) : LengthTorus := fun j => ((h j/(2*π):ℝ):UnitAddCircle)

theorem length_axis_character (j : Fin 4) (n : ℤ) (x : LengthTorus) :
    mFourier (Pi.single j n) x = fourier n (x j) := by
  rw [mFourier,ContinuousMap.coe_mk,Finset.prod_eq_single j]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- All carrier modes have extensions on the same length torus with a
common budget. The two oriented hops and all four axes are summed with
their physical signs. -/
theorem physical_hop_extension (w : ℝ) :
    ∃ (B : ℝ) (T : Frequency → Symbol), 0 ≤ B ∧ ∀ k, Represents B (T k) ∧
      ∀ h, (∀ j, h j ∈ Icc (1:ℝ) 2) → T k (lengthPoint h) = wilsonFreeHop w k h := by
  obtain ⟨C,a,hC,sc,eval⟩ := wilson_free_hop_wiener_series w
  let c := fun p : (Fin 4 × Bool) × ℤ => a p.1.1 p.1.2 p.2
  let f := fun (k : Frequency) (p : (Fin 4 × Bool) × ℤ) =>
    (Pi.single p.1.1 (if p.1.2 then p.2+k p.1.1 else p.2-k p.1.1) : Frequency)
  let T := fun (k : Frequency) (x : LengthTorus) => ∑' p, mFourier (f k p) x • c p
  have hc : Summable (fun p => ‖c p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun p => (sc p.1 p.2).1, (hasSum_fintype _).summable⟩
  refine ⟨8*C,T,by positivity,?_⟩
  intro k
  constructor
  · apply of_atoms (f k) c hc
    rw [hc.tsum_prod,tsum_fintype]
    calc
      _ ≤ ∑ _ : Fin 4 × Bool, C := Finset.sum_le_sum (fun p _ => (sc p.1 p.2).2)
      _ = _ := by simp [nsmul_eq_mul]
  · intro h hh
    have hsum : Summable (fun p => mFourier (f k p) (lengthPoint h) • c p) :=
      Summable.of_norm (by simpa only [norm_smul,norm_character,one_mul] using hc)
    rw [eval k h hh]
    dsimp only [T]
    rw [hsum.tsum_prod,tsum_fintype,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fintype.sum_bool,f,Bool.false_eq_true,if_false,if_true,length_axis_character,c,lengthPoint]

/-- For every sufficiently large principal symbol pₖ, the sums of
actual matrix Fourier coefficient norms are ≤ 2/pₖ for the inverse
and ≤ 2B/pₖ² for the difference. On the preparation box the inverse
is the one of the original action. -/
theorem physical_high_mode_coefficients (m w : ℝ) :
    ∃ (B : ℝ) (T : Frequency → Symbol), 0 ≤ B ∧ ∀ k,
      (∀ h, (∀ j, h j ∈ Icc (1:ℝ) 2) → T k (lengthPoint h) = wilsonFreeHop w k h) ∧
      let p := wilsonPrincipal m w k
      let S : Symbol := fun x => ((p:ℂ) • (1:DiracMatrix)+T k x)⁻¹
      let D : Symbol := fun x => S x - (p:ℂ)⁻¹ • 1
      0 < p → 2*B ≤ p →
        (Summable (fun q => ‖mFourierCoeff S q‖) ∧ (∑' q, ‖mFourierCoeff S q‖) ≤ 2/p) ∧
        (Summable (fun q => ‖mFourierCoeff D q‖) ∧ (∑' q, ‖mFourierCoeff D q‖) ≤ 2*B/p^2) := by
  obtain ⟨B,T,hB,H⟩ := physical_hop_extension w
  refine ⟨B,T,hB,fun k => ⟨(H k).2,?_⟩⟩
  intro p S D hp hcut
  obtain ⟨hS,hD⟩ := high_inverse (H k).1 hB hp hcut
  exact ⟨hS.coefficient_bound,hD.coefficient_bound⟩

/-- The complement of the large-principal-symbol region is finite on
the entire charged lattice for every m>0, w≥0. -/
theorem low_modes_finite {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ w) (A : ℝ) :
    {k : Frequency | wilsonPrincipal m w k < A}.Finite := by
  let N := ⌈max 0 (A/(m+4*w))⌉₊
  apply (FurtherCurvatureShell.modeBox N).finite_toSet.subset
  intro k hk
  apply (FurtherCurvatureShell.mem_modeBox N k).mpr
  intro i
  have hm' : 0 < m+4*w := by positivity
  have hsum : (k i:ℝ)^2 ≤ ∑ j : Fin 4, (k j:ℝ)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j:ℝ)) (Finset.mem_univ i)
  have H : (1+∑ j : Fin 4, (k j:ℝ)^2)^2 < A/(m+4*w) :=
    (lt_div_iff₀ hm').mpr (by simpa only [wilsonPrincipal,mul_comm] using hk)
  have habs : ((k i).natAbs : ℝ) = |(k i:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hu : ((k i).natAbs : ℝ) ≤ A/(m+4*w) := by
    rw [habs]
    nlinarith [sq_nonneg (|(k i:ℝ)|-1),sq_abs (k i:ℝ),
      sq_nonneg (∑ j : Fin 4, (k j:ℝ)^2),Finset.sum_nonneg (s := Finset.univ) (fun (j:Fin 4) _ => sq_nonneg (k j:ℝ))]
  exact_mod_cast hu.trans ((le_max_right _ _).trans (Nat.le_ceil _))

end UV.WilsonWiener
