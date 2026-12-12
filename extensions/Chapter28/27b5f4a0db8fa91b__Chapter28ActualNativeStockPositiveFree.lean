import CannasHarness.Chapter28ActualFullStockPairMarkEquivalence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualFullStockPairMarkEquivalence

abbrev ActualGaugeStockSpace (I J:Type) := (J→Circle)×((J→ℝ)×(I→Complex))

/-- Trivial stabilizer means exactly trivial stabilizer in the
original group, not just in one factor of a stock presentation. -/
def ActualGaugeOriginalPointFree {H P:Type} [One H] (a:H→P→P) (p:P) : Prop :=
  ∀h:H,a h p=p→h=1

variable {I J N E M:Type} [Fintype I] [Fintype J] [Fintype N]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => ActualGaugeStockSpace I J
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

/-- The all-positive squared-radius stratum, with all native
complex coordinates nonzero. Includes the empty-active-set case. -/
def ActualStockPositiveAxes (I J:Type) : Set (ActualGaugeStockSpace I J) :=
  {x | ∀i:I,x.2.2 i≠0}

omit [Fintype I] [Fintype J] in
theorem actualStockPositiveAxes_iff_normSq_pos (x:X) :
    x∈ActualStockPositiveAxes I J↔∀i:I,0<Complex.normSq (x.2.2 i) := by
  change (∀i:I,x.2.2 i≠0)↔∀i:I,0<Complex.normSq (x.2.2 i)
  simp only [Complex.normSq_pos]

omit [Fintype J] in
theorem actualStockPositiveAxes_isOpen : IsOpen (ActualStockPositiveAxes I J) := by
  have h : ActualStockPositiveAxes I J=⋂i:I,{x:X | x.2.2 i≠0} := by
    ext x
    simp [ActualStockPositiveAxes]
  rw [h]
  exact isOpen_iInter_of_finite (fun i↦isOpen_ne.preimage
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))

omit [Fintype I] [Fintype J] in
theorem actualStockPositiveAxes_dense : Dense (ActualStockPositiveAxes I J) := by
  have h : Dense ((univ:Set I).pi (fun _↦({(0:Complex)}ᶜ:Set Complex))) :=
    dense_pi univ (fun _ _↦dense_compl_singleton (0:Complex))
  have h₁ : Dense ((univ:Set L)×ˢ((univ:Set F)×ˢ(univ:Set I).pi (fun _↦({(0:Complex)}ᶜ:Set Complex)))) :=
    dense_univ.prod (dense_univ.prod h)
  apply h₁.mono
  intro x hx i
  exact (mem_pi.mp hx.2.2 i (mem_univ _))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- Package the already constructed literal affine chart and its
actual ambient integer marking. Neither a gauge nor any freeness
assertion is part of the chart data. -/
structure ActualOriginalFullMarkedStockGaugeChart
    (I J:Type) [Fintype I] [Fintype J] (ψ:SmoothAction Dɢ G E M) (μ:M→V) where
  lattice : Basis (I⊕J) ℤ (N→ℤ)
  realBasis : Basis (I⊕J) ℝ (N→ℝ)
  isotropy : Subgroup G
  characters : isotropy≃*(I→Circle)
  mark : ∀c:I→Circle,(characters.symm c).val=integerTorusHom (fun n i↦lattice (Sum.inl i) n) c
  affine : ActualStockMixedAffineChart (J→ℝ) lattice realBasis isotropy
    (actualFullStockCharacterRepresentation I isotropy characters.toMonoidHom)
    (ContinuousLinearEquiv.refl ℝ (I→Complex)) (Equiv.refl I) 1 ψ μ

theorem actualOriginalStockGaugeChart_pairAction
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (a:P) (x:X) (hx:x∈A.affine.nativeChart.source) :
    actualStockOverlapPairAction a x∈A.affine.nativeChart.source ∧
      A.affine.nativeChart (actualStockOverlapPairAction a x)=
        ψ.action (actualStockOverlapPairMark A.lattice a) (A.affine.nativeChart x) :=
  actualStockAffineChart_pairAction ψ μ A.lattice A.realBasis A.isotropy A.characters A.mark A.affine a x hx

variable [DecidableEq I]

/-- Sharp original freeness at a concrete chart source point.
A zero slot has a real nontrivial original circle stabilizer;
with every slot nonzero, the full integral mark rules out a
remaining finite or disconnected stabilizer. -/
theorem actualOriginalStockGaugeChart_free_iff_positive
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (x:X) (hx:x∈A.affine.nativeChart.source) :
    ActualGaugeOriginalPointFree ψ.action (A.affine.nativeChart x) ↔ x∈ActualStockPositiveAxes I J := by
  have hM := actualStockOverlapPairMark_bijective A.lattice
  constructor
  · intro hf i hi
    let c := -(1:Circle)
    let a:P := (1,actualStockSinglePhase i c)
    have he : actualStockOverlapPairAction a x=x := by
      change actualStockOverlapPairAction (1,actualStockSinglePhase i c) x=x
      rw [actualStockOverlapPairAction_single]
      refine Prod.ext rfl (Prod.ext rfl (funext ?_))
      intro j
      by_cases hij:j=i
      · subst j
        rw [actualStockSingleRotate_read,hi,mul_zero]
      · exact actualStockSingleRotate_other hij c x
    have hA := (actualOriginalStockGaugeChart_pairAction ψ μ A a x hx).2
    rw [he] at hA
    have h1 : actualStockOverlapPairMark A.lattice a=1 := hf _ hA.symm
    have h2 : a=1 := hM.1 (h1.trans (map_one (actualStockOverlapPairMark A.lattice)).symm)
    have h3 := congrArg (fun p:P↦p.2 i) h2
    have h4 : c=1 := by simpa [a,actualStockSinglePhase] using h3
    exact Circle.neg_ne_self 1 h4
  · intro hPos g hg
    obtain ⟨a,rfl⟩ := hM.2 g
    obtain ⟨hxA,hEq⟩ := actualOriginalStockGaugeChart_pairAction ψ μ A a x hx
    have ha : actualStockOverlapPairAction a x=x := A.affine.nativeChart.injOn hxA hx (hEq.trans hg)
    have hA : a=1 := by
      refine Prod.ext ?_ (funext ?_)
      · have he := congrArg (fun y:X↦y.1) ha
        change a.1*x.1=x.1 at he
        exact mul_right_cancel (he.trans (one_mul _).symm)
      · intro i
        have he := congrArg (fun y:X↦y.2.2 i) ha
        change (a.2 i:Complex)*x.2.2 i=x.2.2 i at he
        apply Circle.ext
        change (a.2 i:Complex)=1
        exact mul_right_cancel₀ (hPos i) (he.trans (one_mul _).symm)
    rw [hA,map_one]

omit [DecidableEq I] in
/-- An actual equivariant partial comparison preserves and
reflects freeness, by native injectivity on its real source. -/
theorem actualOriginalGaugeComparison_free_iff {H:Type} [One H] (a:H→M→M)
    (b:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞)
    (hb:∀g:H,∀p∈b.source,a g p∈b.source ∧ b (a g p)=a g (b p)) (p:M) (hp:p∈b.source) :
    ActualGaugeOriginalPointFree a (b p)↔ActualGaugeOriginalPointFree a p := by
  constructor
  · intro hf g he
    apply hf g
    rw [←(hb g p hp).2,he]
  · intro hf g he
    exact hf g (b.injOn (hb g p hp).1 hp ((hb g p hp).2.trans he))

#print axioms actualStockPositiveAxes_iff_normSq_pos
#print axioms actualStockPositiveAxes_isOpen
#print axioms actualStockPositiveAxes_dense
#print axioms actualOriginalStockGaugeChart_pairAction
#print axioms actualOriginalStockGaugeChart_free_iff_positive
#print axioms actualOriginalGaugeComparison_free_iff
end CannasHarness.Chapter28ActualNativeStockPositiveFree
