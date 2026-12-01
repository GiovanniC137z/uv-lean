import UV.NeutralTipPairKernel
import UV.NeutralTipSpatialModes

/-! Normalized constant spatial waves as actual CAR modes in the one-hop
matrix element. Spatial mode coordinates are independent of electric charge
and of the Maxwell field realization. -/
noncomputable section
namespace UV.NeutralTipPair
open UV.SectorPlane UV.NeutralTipMaxwell UV.NeutralTipCharge MeasureTheory Real Filter Set
open scoped ComplexInnerProductSpace ENNReal

abbrev Position (b : CellBasis) := Lp ℂ 2 (cellMeasure b)
def constantWave (b : CellBasis) : ℂ := ((sqrt (boxVolume b))⁻¹ : ℝ)

private theorem normalization (b : CellBasis) :
    (constantWave b)^2*(boxVolume b:ℂ)=1 := by
  simp only [constantWave,Complex.ofReal_inv,inv_pow,←Complex.ofReal_pow,sq_sqrt (box_volume_pos b).le,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (box_volume_pos b).ne')]

/-- A complete one-particle basis with a representative of its prepared
mode equal everywhere to the specified normalized constant wave. -/
theorem constant_mode_basis (b : CellBasis) :
    ∃ (S : Set (Position b)) (B : HilbertBasis S ℂ (Position b)) (i₀ : S)
      (u : S→Spatial→ℂ), (∀ i,Measurable (u i)) ∧
      (∀ i,u i =ᵐ[cellMeasure b] B i) ∧ (∀ x,u i₀ x=constantWave b) := by
  classical
  let n := constantWave b
  have hn : MemLp (fun _ : Spatial => n) 2 (cellMeasure b) := memLp_const _
  let v := hn.toLp (fun _ => n)
  have unit : ⟪v,v⟫=1 := by
    rw [L2.inner_def]
    calc
      _ = ∫ _ : Spatial, n^2 ∂cellMeasure b := by
        apply integral_congr_ae
        filter_upwards [hn.coeFn_toLp] with x hx
        simp only [v,hx,RCLike.inner_apply]
        simp [n,constantWave,pow_two]
      _ = 1 := by
        rw [integral_const]
        simpa [cellMeasure,Measure.real,boxVolume,Complex.real_smul,mul_comm] using normalization b
  have on : Orthonormal ℂ ((↑) : ({v}:Set (Position b))→Position b) := by
    rw [orthonormal_iff_ite]
    intro a c
    have ha := Set.mem_singleton_iff.mp a.property
    have hc := Set.mem_singleton_iff.mp c.property
    rw [ha,hc,if_pos (Subtype.ext (ha.trans hc.symm)),unit]
  obtain ⟨S,B,inc,co⟩ := on.exists_hilbertBasis_extension
  let i₀ : S := ⟨v,inc (Set.mem_singleton v)⟩
  refine ⟨S,B,i₀,fun i => if i=i₀ then fun _ => n else B i,?_,?_,?_⟩
  · intro i
    dsimp only
    split <;> first | exact measurable_const | exact (Lp.stronglyMeasurable (B i)).measurable
  · intro i
    dsimp only
    split
    · rename_i eqn
      subst i
      rw [co]
      exact hn.coeFn_toLp.symm
    · exact Filter.EventuallyEq.rfl
  · intro x
    simp [n]

/-- Any bounded measurable lifted phase defines an actual matter-vacuum
column. Taking the constant product mode gives the normalized cell integral. -/
theorem constant_mode_hop {S K : Type*} [LinearOrder K] {b : CellBasis}
    (u : S→Spatial→ℂ) (mu : ∀ i, Measurable (u i)) (hu : ∀ i,MemLp (u i) 2 (cellMeasure b))
    (ou : Orthonormal ℂ (fun i => (hu i).toLp (u i))) (i₀ : S) (hc : ∀ x,u i₀ x=constantWave b)
    (p h : S→K) (ip : Function.Injective p) (ih : Function.Injective h) (dis : ∀ i j,p i≠h j)
    {t : ℝ} (ht : 0<t) (F : Spatial→Spatial→ℂ) (me : Measurable (Function.uncurry F)) (cap : ∀ x z,‖F x z‖≤1) :
    let k := fun q : Spatial×Spatial => liftedPairKernel b t F q.1 q.2
    let c := fun a : S×S => ∫ q,star (u a.1 q.1*u a.2 q.2)*k q ∂pairMeasure b
    ∃ w : Matter K, Tendsto (fun D => finiteHop p h c D vacuum) atTop (nhds w) ∧
      ⟪pairState (p i₀) (h i₀),w⟫=constantPairEntry b t F := by
  intro k c
  have hk := lifted_pair_memLp b ht F me cap
  obtain ⟨w,lim,ev,_⟩ := position_pair_vacuum_column p h ip ih dis u u mu mu hu hu ou ou k hk
  refine ⟨w,lim,(ev (i₀,i₀)).trans ?_⟩
  have self : star (constantWave b * constantWave b) = (constantWave b)^2 := by
    change (starRingEnd ℂ) (_ * _) = _
    simp [constantWave,pow_two]
  simp only [hc,self]
  rw [integral_const_mul, integral_prod k (hk.integrable (by norm_num))]
  unfold constantPairEntry constantWave cellMeasure k
  rw [Complex.ofReal_inv]

end UV.NeutralTipPair
