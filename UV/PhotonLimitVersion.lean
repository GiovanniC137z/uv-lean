import UV.PhotonLimitRapid

/-! Every mean-square continuous process on a separable index space has a jointly measurable version. The equality is almost sure at each prescribed observation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Law
variable (D:Law)
variable {E:Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (X:E→D.H)


omit [TopologicalSpace E] [OpensMeasurableSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E] in
structure Version where
  value:E→D.Ω→ℝ
  joint:Measurable (Function.uncurry value)
  agrees:∀ u,value u=ᵐ[D.μ] ⇑(X u)

theorem version (c:Continuous X):Nonempty (D.Version X):=by
  classical
  obtain ⟨s,l⟩:=TopologicalSpace.exists_dense_seq E
  let p (n:ℕ) (x:E) (k:ℕ):=dist (X x) (X (s k))<(1/2:ℝ)^n
  have ex (n:ℕ) (x:E):∃ k,p n x k:=by
    refine l.exists_mem_open (s:={y|dist (X x) (X y)<(1/2:ℝ)^n})
      (isOpen_lt (continuous_const.dist c) continuous_const) ⟨x,?_⟩
    change dist (X x) (X x)<(1/2:ℝ)^n
    rw [dist_self];positivity
  let j (n:ℕ) (x:E):=Nat.find (ex n x)
  have m (n:ℕ):Measurable (j n):=measurable_find (ex n) fun k=>
    (isOpen_lt (c.dist continuous_const) continuous_const).measurableSet
  let g (n:ℕ) (z:E×D.Ω):=X (s (j n z.1)) z.2
  have a:Measurable (fun z:D.Ω×ℕ=>X (s z.2) z.1):=
    measurable_from_prod_countable_left fun k=>(Lp.stronglyMeasurable (X (s k))).measurable
  have b (n:ℕ):Measurable (g n):=
    a.comp (measurable_snd.prodMk ((m n).comp measurable_fst))
  refine ⟨⟨fun x ω=>limUnder atTop fun n=>g n (x,ω),
    (StronglyMeasurable.limUnder (f:=g) (l:=atTop) fun n=>(b n).stronglyMeasurable).measurable,?_⟩⟩
  intro x
  filter_upwards [D.rapid (fun n=>X (s (j n x))) (X x) (fun n=>Nat.find_spec (ex n x))] with ω h
  exact h.limUnder_eq

end Law
end UV.PhotonLimit
