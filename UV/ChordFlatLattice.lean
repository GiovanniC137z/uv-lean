import UV.ChordFlatVacuum
import UV.ChordFinishPattern

/-! Position periods and graph momenta are dual. The basis supplied to
the graph theorem is the reciprocal one, never the position basis. -/
noncomputable section
namespace UV.RelativeSoft.ChordFrame
open Real MeasureTheory UV.HeatLinkMarks UV.FurtherCurvatureShell
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

def reciprocal : NormalReciprocalBasis :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map D.equiv.toLinearEquiv

theorem coordinates (q : V) (i : Fin 4) :
    D.reciprocal.repr q i = D.equiv.symm q i := by
  simp [reciprocal, Module.Basis.map_repr]

theorem mem_reciprocal (q : V) :
    q ∈ NormalReciprocalLattice D.reciprocal ↔ ∃ k : TorusMode, D.mom k=q := by
  rw [NormalReciprocalLattice,Module.Basis.mem_span_iff_repr_mem]
  simp_rw [coordinates]
  constructor
  · intro h
    choose k hk using h
    refine ⟨k,?_⟩
    change D.equiv (ChargedDirichlet.modeVector k) = q
    apply D.equiv.symm.injective
    rw [D.equiv.symm_apply_apply]
    ext i
    exact hk i
  · rintro ⟨k,rfl⟩ i
    refine ⟨k i,?_⟩
    change _ = D.equiv.symm (D.equiv (ChargedDirichlet.modeVector k)) i
    rw [D.equiv.symm_apply_apply]
    rfl

theorem periodic_iff (q : V) :
    (∀ w : NormalReciprocalLattice D.basis, phase q w = 1) ↔
      q ∈ NormalReciprocalLattice D.reciprocal := by
  rw [D.mem_reciprocal]
  constructor
  · intro h
    have read (i : Fin 4) : ∃ n : ℤ, D.equiv.symm q i = n := by
      have w : D.basis i ∈ NormalReciprocalLattice D.basis :=
        Submodule.subset_span (Set.mem_range_self _)
      obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (h ⟨_,w⟩)
      refine ⟨n,?_⟩
      have he : ⟪D.basis i,q⟫ = n*(2*π) := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_ofNat]
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [mul_assoc]
        exact hn
      apply mul_left_cancel₀ (by positivity : 2*π≠0)
      rw [←D.pair]
      change ⟪D.basis i,D.equiv (D.equiv.symm q)⟫ = _
      rw [D.equiv.apply_symm_apply,he,mul_comm]
    choose k hk using read
    refine ⟨k,?_⟩
    change D.equiv (ChargedDirichlet.modeVector k)=q
    apply D.equiv.symm.injective
    rw [D.equiv.symm_apply_apply]
    ext i
    exact (hk i).symm
  · rintro ⟨k,rfl⟩
    exact D.character k

/-- A single depth law with all positive integer inverse moments suffices
for every finite labelled pattern, including nonintegral lapse exponents. -/
theorem all_orders {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {m κ α : ℝ} (hm : 0<m) (hκ : 0<κ) (hα : 0<α) (r : Y → ℝ)
    (hr : Measurable r) (hp : ∀ y, 0<r y) (hr1 : ∀ y, r y ≤ 1)
    (mom : ∀ n : ℕ, 0<n → Integrable (fun y => (r y)⁻¹^n) μ)
    (p : ElectricOrders.Pattern D.reciprocal) :
    (∀ y, Summable (fun z => ‖p.relativeTerm m (sqrt (κ*(r y)^α)) (r y) z‖)) ∧
    Integrable (fun y => ∑' z, ‖p.relativeTerm m (sqrt (κ*(r y)^α)) (r y) z‖) μ := by
  apply p.relative_absolute μ hm hκ hα r hr hp hr1
  let a := 2*α*p.topology.cycles+2*p.topology.photons
  obtain ⟨n,hn⟩ := exists_nat_gt a
  have ha : 0≤a := by unfold a; positivity
  have hn' : 0<n := by exact_mod_cast ha.trans_lt hn
  apply (mom n hn').mono' (hr.pow_const (-a)).aestronglyMeasurable
  refine ae_of_all _ (fun y => ?_)
  change ‖(r y)^(-a)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp y).le _),inv_pow,←Real.rpow_natCast,
    ←Real.rpow_neg (hp y).le]
  exact Real.rpow_le_rpow_of_exponent_ge (hp y) (hr1 y) (neg_le_neg hn.le)

end UV.RelativeSoft.ChordFrame
