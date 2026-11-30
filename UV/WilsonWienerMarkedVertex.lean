import UV.WilsonWienerSegmentMark

/-! A multiply marked physical hop retains its signed shift character,
oriented Dirac spin matrix and each Fourier transfer, including zeros. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus AddCircle
open scoped Matrix.Norms.L2Operator

theorem scalar_word {n : ℕ} (f : Fin n → LengthTorus → ℂ) (B : Fin n → ℝ)
    (h : ∀ i, Represents (B i) (fun x => f i x • (1:DiracMatrix))) :
    Represents (∏ i,B i) (fun x => (∏ i,f i x) • (1:DiracMatrix)) := by
  induction n with
  | zero => simpa using represents_one
  | succ n ih =>
    rw [Fin.prod_univ_succ]; simp_rw [Fin.prod_univ_succ (fun i => f i _)]
    simpa only [smul_mul_smul,one_mul] using (h 0).product (ih (fun i => f i.succ) (fun i => B i.succ) (fun i => h i.succ))

def markedVertex {n : ℕ} (R L : ℝ → ℝ) (w : ℝ) (j : Fin 4) (s : Bool) (k : Frequency)
    (p : Fin n → Frequency) (x : LengthTorus) : DiracMatrix :=
  (((-Complex.I)^n * mFourier (Pi.single j (wilsonHopSign s*k j)) x *
    ∏ i,axisMark L j s (p i j) x) • orientedHop R w (j,s) x)

theorem marked_vertex_on_box {R L : ℝ → ℝ}
    (hr : ∀ t∈Icc (1:ℝ) 2,R (cos t)=t⁻¹) (hl : ∀ t∈Icc (1:ℝ) 2,L (cos t)=t)
    {n : ℕ} (w : ℝ) (j : Fin 4) (s : Bool) (k : Frequency) (p : Fin n → Frequency)
    (h : Chart) (hh : h j∈Icc (1:ℝ) 2) :
    markedVertex R L w j s k p (lengthPoint h) =
      ((-Complex.I)^n * wilsonMarkCharacter (wilsonHopSign s*k j) (h j) *
        ∏ i,wilsonSegmentMark (p i j) ((wilsonHopSign s:ℝ)*h j)) •
        wilsonVisitSpin j (wilsonHopSign s) (h j) w := by
  have spin : orientedHop R w (j,s) (lengthPoint h) = wilsonVisitSpin j (wilsonHopSign s) (h j) w := by
    simp only [orientedHop,reciprocalOn,wave_on_lengthPoint,Complex.exp_ofReal_mul_I_re,
      Int.cast_one,one_mul,hr _ hh,wilsonVisitSpin]
    cases s <;> simp [wilsonHopSign,div_eq_mul_inv,mul_inv_rev,mul_comm]
  simp only [markedVertex,physical_mark hl _ _ _ _ hh,length_axis_character,wave_on_lengthPoint,
    wilsonMarkCharacter,spin,Complex.ofReal_mul,Complex.ofReal_intCast]

/-- There is one oriented-spin bound D and one mark bound C independent
of the charged mode, axial directions, signs and photon transfers. -/
theorem marked_vertex_budget (w : ℝ) :
    ∃ (R L : ℝ → ℝ) (D C : ℝ), (∀ t∈Icc (1:ℝ) 2,R (cos t)=t⁻¹) ∧
      (∀ t∈Icc (1:ℝ) 2,L (cos t)=t) ∧ 0≤D ∧ 0<C ∧
      ∀ {n : ℕ} (j : Fin 4) (s : Bool) (k : Frequency) (p : Fin n → Frequency),
        Represents (D*C^n*∏ i,markScale (p i j)) (markedVertex R L w j s k p) := by
  obtain ⟨R,sr,box⟩ := reciprocal_cosine_extension
  obtain ⟨L,C,_,win,hC,mark⟩ := segment_budget
  obtain ⟨D,hD,spin⟩ := smooth_family_budget (orientedHop R w) (oriented_hop_smooth sr w)
  refine ⟨R,L,D,C,box,win,hD,hC,fun {n} j s k p => ?_⟩
  let z := fun i : Fin n => axisMark L j s (p i j)
  let q := (Pi.single j (wilsonHopSign s*k j) : Frequency)
  have word := scalar_word z (fun i => C*markScale (p i j)) (fun i => mark j s (p i j))
  have h := ((((character_spin q).product word).product (spin (j,s))).scale ((-Complex.I)^n))
  convert h using 1
  · simp only [norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    ring
  · funext x
    simp only [markedVertex,one_mul,smul_mul_assoc,smul_smul,z,q]
    congr 1; ring

end UV.WilsonWiener
