import CannasHarness.Chapter27ActualHW21OriginalRealMorseBott

/-! Independent original scope: the scalar moment of any real Lie
direction, the literal critical submanifolds and original Hessian,
and even dimensions of the positive and negative eigenvector spans. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open CannasHarness.Smooth.Ch27HW21OriginalFixed
open CannasHarness.Smooth.Ch27HW21RealHessian
open CannasHarness.Smooth.Ch27HW21HessianEven
open CannasHarness.Smooth.Ch06RiemannianCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ E] [CompactSpace M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "OP" => (E →L[ℝ] E)
local notation "CPD" => PartialDiffeomorph IM IM M E ∞
local notation "JM" => ((p : M) → TangentSpace IM p →L[ℝ] TangentSpace IM p)
local instance : ChartedSpace D T := standardCircleProductChartedSpace K

theorem rawOriginalHW21_3_MorseBottEven
    (ψ : SmoothAction D T E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hψ : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ) :
    ∃ (J : JM) (g : SmoothRiemannianMetric E M),
      (∀ p : M, ∀ u v : E, (g.metric p).bilinear u v = Form.eval₂ w.form p u (J p v)) ∧
      ∀ X : D, ∃ x : K → ℝ, actualStockPeriodExponentialJet x = X ∧
        ContMDiff IM IR ∞ (fun q : M => μ q X) ∧
        {p : M | (mfderiv IM IR (fun q : M => μ q X) p : E →L[ℝ] ℝ) = 0} =
          {p : M | ∀ a ∈ closure (Set.range (fun t : ℝ => fun j : K =>
            Circle.exp (2 * Real.pi * (t * x j)))), ψ.action a p = p} ∧
        let G := hw21RealClosureGroup x
        (Set.range (connectedComponent : HW21OriginalFix ψ G → Set (HW21OriginalFix ψ G))).Finite ∧
        letI : CompleteSpace E := FiniteDimensional.complete ℝ E
        ∀ p : HW21OriginalFix ψ G,
          let F := HW21FixedSpace ψ G p.val
          let Cc := HW21FixedComponent ψ G p
          letI := hw21ComponentChartedSpace ψ G p
          letI := hw21Component_isManifold ψ G p
          let i : Cc → M := fun q => q.val.val
          Even (Module.finrank ℝ F) ∧ Topology.IsClosedEmbedding i ∧ ContMDiff 𝓘(ℝ,F) IM ∞ i ∧
          (∃ wC : SymplecticForm F Cc, wC.form = Form.pullback (E := F) i w.form) ∧
          ∀ q : Cc, Function.Injective (mfderiv 𝓘(ℝ,F) IM i q) ∧
            ∃ C : CPD, q.val.val ∈ C.source ∧ C q.val.val = 0 ∧
            (mfderiv IM IM C q.val.val : OP) = ContinuousLinearMap.id ℝ E ∧
            let S : E →ₗ[ℝ] E := (hw21OriginalRealMetricHessian ψ x q.val.val J).toLinearMap
            let P := Submodule.span ℝ {u : E | ∃ a : ℝ, 0 < a ∧ S u = a • u}
            let N := Submodule.span ℝ {u : E | ∃ a : ℝ, a < 0 ∧ S u = a • u}
            (∀ u v : E, (g.metric q.val.val).bilinear (S u) v =
              fderiv ℝ (fderiv ℝ (fun y : E => μ (C.symm y) X)) 0 u v) ∧
            S.ker = (mfderiv 𝓘(ℝ,F) IM i q).toLinearMap.range ∧
            IsCompl S.ker (P ⊔ N) ∧ Disjoint P N ∧
            Even (Module.finrank ℝ P) ∧ Even (Module.finrank ℝ N) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨J,g,hg,hM⟩ := hw21OriginalRealMoment_morseBott ψ w μ hψ hμ
  refine ⟨J,g,hg,?_⟩
  intro X
  obtain ⟨x,hx,hS,hCrit,hF,hC⟩ := hM X
  let G := hw21RealClosureGroup x
  let L : Set T := closure (Set.range (fun t : ℝ => fun j : K =>
    Circle.exp (2 * Real.pi * (t * x j))))
  have hh : (G : Set T) = L := hw21RealClosureGroup_carrier x
  have hL (a : T) : a ∈ G ↔ a ∈ L := by
    change a ∈ (G : Set T) ↔ a ∈ L
    rw [hh]
  refine ⟨x,hx,hS,?_,hF,?_⟩
  · rw [hCrit]
    ext p
    change (p ∈ hw21SubgroupFix ψ G) ↔ ∀ a ∈ L, ψ.action a p = p
    constructor
    · exact fun h a ha => h ⟨a,(hL a).mpr ha⟩
    · exact fun h a => h a.val ((hL a.val).mp a.property)
  · intro p
    obtain ⟨hE,hI,hSm,hW,hQ⟩ := hC p
    refine ⟨hE,hI,hSm,hW,?_⟩
    intro q
    obtain ⟨hInj,C,hC0,hKer,hComp,hDis,hP,hN⟩ := hQ q
    refine ⟨hInj,C,hC0.source,hC0.center,hC0.identity_jet,?_,hKer,hComp,hDis,hP,hN⟩
    intro u v
    rw [←hx]
    exact hC0.pairing u v

#print axioms rawOriginalHW21_3_MorseBottEven
