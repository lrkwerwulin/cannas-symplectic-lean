import CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalCrossMarkGaugeAgreement
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualFullStockPairMarkEquivalence
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain

variable {I J I' J' N E M:Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "D'" => CircleProductModel J'
local notation "L" => (J→Circle)
local notation "L'" => (J'→Circle)
local notation "F" => (J→ℝ)
local notation "F'" => (J'→ℝ)
local notation "W" => (I→Complex)
local notation "W'" => (I'→Complex)
local notation "C" => (I→Circle)
local notation "C'" => (I'→Circle)
local notation "X" => ActualGaugeStockSpace I J
local notation "X'" => ActualGaugeStockSpace I' J'
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "Iₓ'" => 𝓘(ℝ,D'×(F'×W'))
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local notation "Aₓ" => PartialDiffeomorph Iₓ Iₘ X M ∞
local notation "Aₓ'" => PartialDiffeomorph Iₓ' Iₘ X' M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance angleAtlas' : ChartedSpace D' L' := standardCircleProductChartedSpace J'
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)
local instance stockAtlas' : ChartedSpace (D'×(F'×W')) X' := prodChartedSpace D' L' (F'×W') (F'×W')

def actualOriginalCrossMarkMomentLeft (e:Aₓ) (e':Aₓ') (b:T) (μ:M→V)
    (u:μ '' actualOriginalCrossMarkWindow e e' b) : μ '' actualOriginalGaugeChartWindow e b :=
  ⟨u.val,image_mono inter_subset_left u.property⟩

def actualOriginalCrossMarkMomentRight (e:Aₓ) (e':Aₓ') (b:T) (μ:M→V)
    (u:μ '' actualOriginalCrossMarkWindow e e' b) : μ '' actualOriginalGaugeChartWindow e' b :=
  ⟨u.val,image_mono inter_subset_right u.property⟩

/-- The two actual chosen downstairs phase representatives restricted
to the moment image of the *same native common points*. -/
def actualOriginalCrossMarkPairLeft (e:Aₓ) (e':Aₓ') (b:T) (μ:M→V)
    (g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e b e) (μ∘e)) :
    (μ '' actualOriginalCrossMarkWindow e e' b)→(L×C) :=
  g.down∘actualOriginalGaugeChartMomentProjection e b μ∘actualOriginalCrossMarkMomentLeft e e' b μ

def actualOriginalCrossMarkPairRight (e:Aₓ) (e':Aₓ') (b:T) (μ:M→V)
    (g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e' b e') (μ∘e')) :
    (μ '' actualOriginalCrossMarkWindow e e' b)→(L'×C') :=
  g.down∘actualOriginalGaugeChartMomentProjection e' b μ∘actualOriginalCrossMarkMomentRight e e' b μ

/-- Preserve the ambient torus phases and the actual relative
integral transition, with the genuine common physical image and
the condition for nonempty simultaneous free strata explicit. -/
def ActualOriginalCrossMarkPhaseAgreement
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart I' J' ψ μ) (b:T)
    (g:ActualOriginalStockMomentGaugeArrow
      (actualNativeMarkedTransition A.affine.nativeChart b A.affine.nativeChart) (μ∘A.affine.nativeChart))
    (g':ActualOriginalStockMomentGaugeArrow
      (actualNativeMarkedTransition A'.affine.nativeChart b A'.affine.nativeChart) (μ∘A'.affine.nativeChart)) : Prop :=
  let e := A.affine.nativeChart
  let e' := A'.affine.nativeChart
  let U := actualOriginalCrossMarkWindow e e' b
  let P := actualOriginalCrossMarkBothPositive e e' b
  let k := actualOriginalCrossMarkPairLeft e e' b μ g
  let k' := actualOriginalCrossMarkPairRight e e' b μ g'
  let K := actualStockOverlapPairMark A.lattice∘k
  let K' := actualStockOverlapPairMark A'.lattice∘k'
  IsOpen U ∧ IsOpen P ∧ U⊆closure P ∧ (U.Nonempty↔P.Nonempty) ∧
    Continuous K ∧ Continuous K' ∧
    (∀u:μ '' U,K u=K' u) ∧
    (∀u:μ '' U,actualStockCrossChartPairPhase A.lattice A'.lattice (k u)=k' u) ∧
    ∀q:U,∀h:μ q.val∈μ '' U,b q.val=ψ.action (K ⟨μ q.val,h⟩) q.val

variable [DecidableEq I] [DecidableEq I']

/-- The comparison determines its original G-phase uniquely on
the simultaneous free dense stratum. The actual continuous phases
then agree on the entire original attained common domain, including
all singular faces, and their pair readouts differ by exactly the
native relative integer mark. -/
theorem actualOriginalCrossMarkGaugeAgreement
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hμc:Continuous μ) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart I' J' ψ μ) (b:T)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (hbμ:∀q∈b.source,μ (b q)=μ q)
    (g:ActualOriginalStockMomentGaugeArrow
      (actualNativeMarkedTransition A.affine.nativeChart b A.affine.nativeChart) (μ∘A.affine.nativeChart))
    (g':ActualOriginalStockMomentGaugeArrow
      (actualNativeMarkedTransition A'.affine.nativeChart b A'.affine.nativeChart) (μ∘A'.affine.nativeChart)) :
    ActualOriginalCrossMarkPhaseAgreement ψ μ A A' b g g' := by
  let e := A.affine.nativeChart
  let e' := A'.affine.nativeChart
  let U := actualOriginalCrossMarkWindow e e' b
  let P := actualOriginalCrossMarkBothPositive e e' b
  let Y := μ '' U
  let k := actualOriginalCrossMarkPairLeft e e' b μ g
  let k' := actualOriginalCrossMarkPairRight e e' b μ g'
  let K:Y→G := actualStockOverlapPairMark A.lattice∘k
  let K':Y→G := actualStockOverlapPairMark A'.lattice∘k'
  have hC : Continuous K := (actualOriginalGaugeChartWindowPhase_continuous e b μ A.lattice g).comp
    (continuous_subtype_val.subtype_mk _)
  have hC' : Continuous K' := (actualOriginalGaugeChartWindowPhase_continuous e' b μ A'.lattice g').comp
    (continuous_subtype_val.subtype_mk _)
  obtain ⟨hU,hP,hD,hN,hFree⟩ := actualOriginalCrossMarkBothPositive_density ψ μ A A' b hb
  let r:U→Y := fun q↦⟨μ q.val,mem_image_of_mem μ q.property⟩
  have hr : Continuous r := (hμc.comp continuous_subtype_val).subtype_mk _
  have hAct (q:U) : b q.val=ψ.action (K (r q)) q.val :=
    actualOriginalGaugeChartWindowPhase_action ψ μ hInv A b hbμ g q.val q.property.1
      (actualOriginalCrossMarkMomentLeft e e' b μ (r q)).property
  have hAct' (q:U) : b q.val=ψ.action (K' (r q)) q.val :=
    actualOriginalGaugeChartWindowPhase_action ψ μ hInv A' b hbμ g' q.val q.property.2
      (actualOriginalCrossMarkMomentRight e e' b μ (r q)).property
  have hDP : Dense {q:U | q.val∈P} := actualOriginalCrossMarkBothPositive_relativeDense e e' b hD
  have hSame : EqOn (K∘r) (K'∘r) {q:U | q.val∈P} := by
    intro q hq
    have hf := (hFree _ q.property).mp hq
    have h := (hAct q).symm.trans (hAct' q)
    have hfix : ψ.action ((K (r q))⁻¹*K' (r q)) q.val=q.val := by
      rw [ψ.mul,←h,←ψ.mul,inv_mul_cancel,ψ.one]
    change K (r q)=K' (r q)
    exact inv_mul_eq_one.mp (hf _ hfix)
  have hEq : K∘r=K'∘r := Continuous.ext_on hDP (hC.comp hr) (hC'.comp hr) hSame
  have hY (u:Y) : K u=K' u := by
    obtain ⟨q,hq,he⟩ := u.property
    let q' : U := ⟨q,hq⟩
    have hR : r q'=u := Subtype.ext he
    have h := congrFun hEq q'
    change K (r q')=K' (r q') at h
    rwa [hR] at h
  refine ⟨hU,hP,hD,hN,hC,hC',hY,?_,?_⟩
  · intro u
    apply (actualStockOverlapPairMark_bijective A'.lattice).1
    rw [actualStockCrossChartPairPhase_ambient]
    exact hY u
  · intro q h
    exact hAct q

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Construct both proper original chart gauges from the *same*
actual equivariant moment-preserving comparison, then obtain the
cross-mark agreement, with no dense-locus or overlap existence
hypothesis smuggled in. -/
theorem exists_actualOriginalCrossMarkGaugeAgreement
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart I' J' ψ μ) (b:T)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (hbμ:∀q∈b.source,μ (b q)=μ q) :
    let e := A.affine.nativeChart
    let e' := A'.affine.nativeChart
    ∃(g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e b e) (μ∘e))
      (g':ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e' b e') (μ∘e')),
      ActualOriginalCrossMarkPhaseAgreement ψ μ A A' b g g' := by
  intro e e'
  have hInv := actualOriginalMoment_invariant_of_abelian ψ η μ hμ
  obtain ⟨g⟩ := exists_actualOriginalStockMomentGaugeArrow ψ μ hInv ψ μ
    A.lattice A.realBasis A.isotropy A.characters A.mark A.affine A.affine b hb hbμ (fun _↦rfl)
  obtain ⟨g'⟩ := exists_actualOriginalStockMomentGaugeArrow ψ μ hInv ψ μ
    A'.lattice A'.realBasis A'.isotropy A'.characters A'.mark A'.affine A'.affine b hb hbμ (fun _↦rfl)
  exact ⟨g,g',actualOriginalCrossMarkGaugeAgreement ψ μ hμ.smooth.continuous hInv A A' b hb hbμ g g'⟩

#print axioms actualOriginalCrossMarkGaugeAgreement
#print axioms exists_actualOriginalCrossMarkGaugeAgreement
end CannasHarness.Chapter28ActualOriginalCrossMarkGaugeAgreement
