import CannasHarness.Chapter27ActualHW21SubgroupBochnerAverage
import CannasHarness.Chapter28ActualOriginalStockAmbientBochner

/-!
# Actual ambient linear fixed chart for the original arbitrary subgroup

The closed subgroup is used only as a compact measured inherited
subspace. Its topology is not changed. The final chart identifies
fixed points of the given subgroup, not only those of a new group.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 75000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow
open CannasHarness.Chapter28ActualOriginalStockAmbientBochner
open CannasHarness.Chapter28ActualOpenVectorInverseWindow

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompleteSpace E]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local instance hw21ActualChartAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

/-- True invariant ambient partial diffeomorphism at a point fixed by
the compact subgroup. Center jet identity, both open sets, actual
action inverse-chart transport; no genuine subgroup smooth atlas needed. -/
theorem hw21ActualCompactSubgroupBochnerChart (ψ : SmoothAction D T E M) (G : Subgroup T)
    (hG : IsCompact (G : Set T)) (p : M) (hp : p ∈ hw21SubgroupFix ψ G) :
    ∃ C : PartialDiffeomorph IM IM M E ∞, p ∈ C.source ∧ C p = 0 ∧
      HasMFDerivAt IM IM C p (ContinuousLinearMap.id ℝ E) ∧
      ∀ q ∈ C.source, ∀ g : G, ψ.action g q ∈ C.source ∧
        C (ψ.action g q) = hw21SubgroupDerivativeHom ψ G p hp g (C q) := by
  obtain ⟨U,F,hU,hU0,hF,hF0,hFDer,hEquiv⟩ := hw21ActualSubgroupBochnerAverage ψ G hG p hp
  obtain ⟨B,hB0,_,hBComp⟩ := exists_actualOpenVectorPartialDiffeomorph F U hU hF
    (0:E) hU0 (ContinuousLinearEquiv.refl ℝ E) hFDer
  let a := actualSourceCenteredPartialChart (E:=E) p
  let C₀ := a.trans B
  have hpC₀ : p ∈ C₀.source := by
    change p ∈ (chartAt E p).source ∩ (actualSourceCenteredChart (E:=E) p) ⁻¹' B.source
    refine ⟨mem_chart_source E p,?_⟩
    change actualSourceCenteredChart (E:=E) p p ∈ B.source
    rwa [actualSourceCenteredChart_zero]
  let W := hw21SubgroupWindowCore ψ G C₀.source
  have hW : IsOpen W := hw21SubgroupWindowCore_isOpen ψ G hG C₀.open_source
  have hWC : W ⊆ C₀.source := hw21SubgroupWindowCore_subset ψ G C₀.source
  let r := C₀.toOpenPartialHomeomorph.restrOpen W hW
  let C : PartialDiffeomorph IM IM M E ∞ :=
    { toPartialEquiv := r.toPartialEquiv
      open_source := r.open_source
      open_target := r.open_target
      contMDiffOn_toFun := C₀.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := C₀.contMDiffOn_invFun.mono inter_subset_left }
  have hSource : C.source = W := inter_eq_right.mpr hWC
  have hpC : p ∈ C.source := by
    rw [hSource]
    exact fun g => (hp g).symm ▸ hpC₀
  have hVisible (q : M) (hq : q ∈ C.source) :
      q ∈ (chartAt E p).source ∧ actualSourceCenteredChart (E:=E) p q ∈ B.source :=
    hWC (hSource ▸ hq)
  have hInside (q : M) (hq : q ∈ C.source) (g : G) : ψ.action g q ∈ C.source := by
    rw [hSource]
    have hqW : q ∈ W := hSource ▸ hq
    exact hw21SubgroupWindowCore_invariant ψ G C₀.source g hqW
  have hFormula (q : M) (hq : q ∈ C.source) : C q = F (actualSourceCenteredChart (E:=E) p q) :=
    (hBComp (hVisible q hq).2).symm
  have hC0 : C p = 0 := by rw [hFormula p hpC,actualSourceCenteredChart_zero,hF0]
  have hCJet : HasMFDerivAt IM IM C p (ContinuousLinearMap.id ℝ E) := by
    have hd : HasFDerivAt F (ContinuousLinearMap.id ℝ E) (actualSourceCenteredChart (E:=E) p p) := by
      rw [actualSourceCenteredChart_zero]
      exact hFDer
    have hh := hd.hasMFDerivAt.comp p (actualSourceCenteredChart_hasMFDerivAt_self (E:=E) p)
    have kk : HasMFDerivAt IM IM (F ∘ actualSourceCenteredChart (E:=E) p) p
        (ContinuousLinearMap.id ℝ E) :=
      hh.congr_mfderiv (by
        change (ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.id ℝ E) =
          ContinuousLinearMap.id ℝ E
        exact ContinuousLinearMap.id_comp _)
    exact kk.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hpC) hFormula)
  refine ⟨C,hpC,hC0,hCJet,?_⟩
  intro q hq g
  have hgq := hInside q hq g
  have hInv : actualSourceCenteredInverse (E:=E) p (actualSourceCenteredChart (E:=E) p q) = q :=
    actualSourceCenteredInverse_chart p (hVisible q hq).1
  have hInner : actualSourceCenteredAction ψ p (actualSourceCenteredChart (E:=E) p q,g.val) =
      actualSourceCenteredChart (E:=E) p (ψ.action g q) := by
    unfold actualSourceCenteredAction
    rw [hInv]
  have hCore : actualSourceCenteredChart (E:=E) p q ∈ hw21SubgroupCenteredCore ψ G p := by
    constructor
    · change (chartAt E p q-chartAt E p p)+chartAt E p p ∈ (chartAt E p).target
      rw [sub_add_cancel]
      exact (chartAt E p).map_source (hVisible q hq).1
    · change actualSourceCenteredInverse (E:=E) p (actualSourceCenteredChart (E:=E) p q) ∈
          hw21SubgroupWindowCore ψ G (chartAt E p).source
      rw [hInv]
      exact fun a => (hVisible _ (hInside q hq a)).1
  refine ⟨hgq,?_⟩
  rw [hFormula _ hgq,hFormula q hq,←hInner]
  exact hEquiv _ hCore g

variable [T2Space M]

/-- The exact fixed-set linear local model for the given subgroup,
even when it is not closed or is not a manifold. The ambient chart
has genuine smooth inverse and identity derivative at the center. -/
theorem hw21ActualArbitrarySubgroupFixedChart (ψ : SmoothAction D T E M) (G : Subgroup T)
    (p : M) (hp : p ∈ hw21SubgroupFix ψ G) :
    ∃ C : PartialDiffeomorph IM IM M E ∞, p ∈ C.source ∧ C p = 0 ∧
      HasMFDerivAt IM IM C p (ContinuousLinearMap.id ℝ E) ∧
      ∀ q ∈ C.source,
        q ∈ hw21SubgroupFix ψ G ↔ C q ∈ hw21SubgroupFixedTangent ψ G p := by
  let H := G.topologicalClosure
  have hH : IsCompact (H : Set T) := G.isClosed_topologicalClosure.isCompact
  have hpH : p ∈ hw21SubgroupFix ψ H := by
    change p ∈ hw21SubgroupFix ψ G.topologicalClosure
    rwa [hw21SubgroupFix_closure]
  obtain ⟨C,hC,hC0,hJet,hAction⟩ := hw21ActualCompactSubgroupBochnerChart ψ H hH p hpH
  have hFix : hw21SubgroupFix ψ H = hw21SubgroupFix ψ G := hw21SubgroupFix_closure ψ G
  have hTan : hw21SubgroupFixedTangent ψ H p = hw21SubgroupFixedTangent ψ G p :=
    hw21SubgroupFixedTangent_closure ψ G p hp
  refine ⟨C,hC,hC0,hJet,?_⟩
  intro q hq
  rw [←hFix,←hTan]
  constructor
  · intro hqH g
    have h := (hAction q hq g).2
    rw [hqH g] at h
    exact h.symm
  · intro v g
    obtain ⟨hg,he⟩ := hAction q hq g
    have hv : hw21SubgroupDerivativeHom ψ H p hpH g (C q) = C q := v g
    exact C.injOn hg hq (he.trans hv)

/-- The exact inherited local fixed-locus homeomorphism. Both
of its maps are the same ambient chart and inverse, restricted to
the actual original fixed points and derivative fixed vectors. -/
def hw21FixedChartHomeomorph (ψ : SmoothAction D T E M) (G : Subgroup T)
    (p : M) (C : PartialDiffeomorph IM IM M E ∞)
    (hC : ∀ q ∈ C.source, q ∈ hw21SubgroupFix ψ G ↔ C q ∈ hw21SubgroupFixedTangent ψ G p) :
    {q : M // q ∈ C.source ∧ q ∈ hw21SubgroupFix ψ G} ≃ₜ
      {v : hw21SubgroupFixedTangent ψ G p // v.val ∈ C.target} := by
  let A := {q : M // q ∈ C.source ∧ q ∈ hw21SubgroupFix ψ G}
  let B := {v : hw21SubgroupFixedTangent ψ G p // v.val ∈ C.target}
  let f (q : A) : B := ⟨⟨C q.val,(hC q.val q.property.1).mp q.property.2⟩,C.map_source q.property.1⟩
  let g (v : B) : A := ⟨C.symm v.val.val,C.map_target v.property,by
    apply (hC _ (C.map_target v.property)).mpr
    rw [C.right_inv v.property]
    exact v.val.property⟩
  have hf : Continuous (fun q : A => C q.val) :=
    C.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_subtype_val (fun q => q.property.1)
  have hg : Continuous (fun v : B => C.symm v.val.val) :=
    C.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun v => v.property)
  exact {
    toFun := f
    invFun := g
    left_inv := fun q => Subtype.ext (C.left_inv q.property.1)
    right_inv := fun v => Subtype.ext (Subtype.ext (C.right_inv v.property))
    continuous_toFun := (hf.subtype_mk _).subtype_mk _
    continuous_invFun := hg.subtype_mk _ }

omit [CompleteSpace E] [T2Space M] [IsManifold IM ∞ M] in
/-- The genuine linear target of the above local fixed chart is open
in the actual simultaneous fixed linear subspace. -/
theorem hw21FixedChartTarget_open (ψ : SmoothAction D T E M) (G : Subgroup T)
    (p : M) (C : PartialDiffeomorph IM IM M E ∞) :
    IsOpen {v : hw21SubgroupFixedTangent ψ G p | v.val ∈ C.target} :=
  C.open_target.preimage continuous_subtype_val

#print axioms hw21ActualCompactSubgroupBochnerChart
#print axioms hw21ActualArbitrarySubgroupFixedChart
#print axioms hw21FixedChartHomeomorph
#print axioms hw21FixedChartTarget_open
end CannasHarness.Smooth.Ch27HW21ArbitraryFixed
