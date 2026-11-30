import UV.WilsonWienerSummable

/-! Reconstruction of a spin matrix from its absolute Haar coefficients,
and uniform bounds for finite sums of translated length frequencies. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Filter MeasureTheory Finset UnitAddTorus AddCircle
open scoped Matrix.Norms.L2Operator Topology
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem SmoothLength.continuous {F : Symbol} (H : SmoothLength F) : Continuous F := by
  have q : IsOpenQuotientMap chartPoint :=
    IsOpenQuotientMap.piMap (fun _ : Fin 4 => (QuotientAddGroup.isOpenQuotientMap_mk :
      IsOpenQuotientMap (fun t : ℝ => (t : UnitAddCircle))))
  apply q.continuous_comp_iff.mp
  exact (show F ∘ chartPoint = H.lift from funext H.read) |>.symm ▸ H.smooth.continuous

theorem haar_reconstruction {F : Symbol} (cont : Continuous F) (sc : Summable (fun k => ‖mFourierCoeff F k‖)) (x : LengthTorus) :
    (∑' k,mFourier k x • mFourierCoeff F k)=F x := by
  let a := mFourierCoeff F
  have sum : Summable (fun k => mFourier k x • a k) := Summable.of_norm (by simpa only [norm_smul,norm_character,one_mul] using sc)
  ext i j : 1
  let L := (Matrix.entryLinearMap ℂ ℂ i j : DiracMatrix→ₗ[ℂ]ℂ).toContinuousLinearMap
  let f : C(LengthTorus,ℂ) := ⟨L ∘ F,L.continuous.comp cont⟩
  have co (k) : mFourierCoeff f k=L (a k) := by
    let g := fun y => mFourier (-k) y • F y
    have ig : Integrable g := ((mFourier (-k)).continuous.smul cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ y,mFourier (-k) y * L (F y))=L (∫ y,g y)
    rw [←L.integral_comp_comm ig]
    simp only [g,L.map_smul,smul_eq_mul]
  have cs : Summable (mFourierCoeff f) := (funext co).symm ▸ L.summable sc.of_norm
  have ident := hasSum_mFourier_series_apply_of_summable cs x
  have vals := L.hasSum sum.hasSum
  have equ : (fun k => L (mFourier k x • a k))=(fun k => mFourierCoeff f k • mFourier k x) := by
    funext k; rw [co,L.map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  exact (vals.congr_fun fun k => (congrFun equ k).symm).unique ident

theorem uniform_shifted_atoms {ι : Type} [Fintype ι] (G : ι→Symbol) (s : ∀ i,SmoothLength (G i)) :
    ∃ B : ℝ,0≤B ∧ ∀ (f : ι→Frequency),Represents B (fun x => ∑ i,mFourier (f i) x • G i x) := by
  let a i := mFourierCoeff (G i)
  have sc (i) := (s i).summable
  have joint : Summable (fun p : ι × Frequency => ‖a p.1 p.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨sc,(hasSum_fintype _).summable⟩
  refine ⟨∑' p : ι × Frequency,‖a p.1 p.2‖,tsum_nonneg (fun _ => norm_nonneg _),fun f => ?_⟩
  let atoms := fun p : ι × Frequency => f p.1+p.2
  have eq (x) : (∑' p : ι × Frequency,mFourier (atoms p) x • a p.1 p.2)=∑ i,mFourier (f i) x • G i x := by
    have sj : Summable (fun p : ι × Frequency => mFourier (atoms p) x • a p.1 p.2) := Summable.of_norm (by simpa only [norm_smul,norm_character,one_mul] using joint)
    rw [sj.tsum_prod,tsum_fintype]
    apply sum_congr rfl; intro i _
    have recon : (∑' k,mFourier k x • a i k)=G i x := haar_reconstruction (s i).continuous (sc i) x
    have sk : Summable (fun l => mFourier l x • a i l) := Summable.of_norm (by simpa only [norm_smul,norm_character,one_mul] using sc i)
    simp only [atoms,mFourier_add,mul_smul,sk.tsum_const_smul,recon]
  rw [←funext eq]
  exact of_atoms atoms _ joint le_rfl

end UV.WilsonWiener
