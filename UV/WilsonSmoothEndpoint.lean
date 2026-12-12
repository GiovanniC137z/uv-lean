import UV.WilsonSmoothNormalized

/-! The final coefficient identity, with a single countable normalized
graph family for each order. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology
open private UV.WilsonCharge.ofReal_orders from UV.WilsonChargePreparedProbeOrders

def Agreement (m w : ℝ) (L : Law) (W : Weight) (S : Propagator) : Prop :=
  let P := partition L W
  (∀ e,0<P e) ∧ ContDiff ℝ (⊤:ℕ∞) P ∧
  (∀ k, (raw noTests L m w empty empty k).sums (Complex.ofReal (iteratedDeriv k P 0))) ∧
  ∀ {J : Type} [Fintype J] [DecidableEq J] {b : ℕ} (u v : J→ChargedSpace) (t : Boundary b),
    let Q := numerator t L W S u v
    let N := fun e => Q e/(P e:ℂ)
    ContDiff ℝ (⊤:ℕ∞) Q ∧ ContDiff ℝ (⊤:ℕ∞) N ∧
    ∀ n : ℕ, let A := normalized t L m w u v n
      (raw t L m w u v n).sums (iteratedDeriv n Q 0) ∧
      A.sums (taylorCoeffWithin N n Set.univ 0) ∧
      iteratedDeriv n N 0=(n.factorial:ℝ) • (∑' i,A.term i) ∧
      (fun e => N e-∑ k∈range (n+1),e^k • (∑' i,(normalized t L m w u v k).term i)) =o[𝓝 0]
        fun e : ℝ => e^n

/-- Physical Wilson source at g=1. Every normalized electric coefficient
is a sum over the marked charged paths and their Wick contractions,
including the signed products of vacuum graphs from division by P. -/
theorem normalized_source_agreement {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure Lengths) [IsProbabilityMeasure η] :
    ∃ (L : Law) (W : Weight) (S : Propagator), L.d=d ∧ L.η=η ∧ physical hm hw L W S ∧
      Agreement m w L W S := by
  obtain ⟨L,W,S,e₁,e₂,base,pos,sp,den,obs⟩ := physical_smooth_graphs hd hm hw η
  have zero : numerator noTests L W S empty empty = fun e => (partition L W e:ℂ) := by
    funext e
    simp [numerator,test,testedBoundaryWord,openMinor,integral_fun_fst,partition,integral_complex_ofReal]
  have real_vac (k : ℕ) : bareSum noTests L m w empty empty k=(vacuumSum L m w k : ℂ) := by
    have k0 := ((obs empty empty noTests).2.2 k).2.1
    rw [zero,UV.WilsonCharge.ofReal_orders sp] at k0
    exact k0.symm.trans (congrArg Complex.ofReal (den k))
  refine ⟨L,W,S,e₁,e₂,base,pos,sp,?_,?_⟩
  · intro k
    rw [den k,←real_vac k]
    exact raw_sums noTests L hm hw empty empty k
  intro J _ _ b u v t Q N
  obtain ⟨sq,sn,all⟩ := obs u v t
  have sum (k) := normalized_sums t L hm hw real_vac u v k
  refine ⟨sq,sn,fun n => ?_⟩
  obtain ⟨_,un,der,taylor,error⟩ := all n
  refine ⟨un.symm ▸ raw_sums t L hm hw u v n,taylor.symm ▸ sum n,?_,?_⟩
  · exact der.trans (congrArg ((n.factorial:ℝ) • ·) (sum n).2.tsum_eq.symm)
  · simpa only [fun k => (sum k).2.tsum_eq] using error

end UV.WilsonCharge.Bare
