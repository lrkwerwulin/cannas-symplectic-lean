import CannasHarness.Chapter28ActualCrossMarkSharedPhysicalCorner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualCrossMarkPhysicalAffineDifferential
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
open CannasHarness.Chapter28ActualOriginalCrossMarkGaugeAgreement
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualCrossMarkSharedPhysicalCorner
open CannasHarness.Chapter28ActualStockPhysicalSubcornerNeighborhood

local notation "I" => Fin 1
local notation "J" => Fin 1
local notation "K" => Fin 2
local notation "L" => Fin 0
local notation "N" => Fin 2
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D₀" => CircleProductModel J
local notation "D₁" => CircleProductModel L
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas₀ : ChartedSpace D₀ (J→Circle) := standardCircleProductChartedSpace J
local instance angleAtlas₁ : ChartedSpace D₁ (L→Circle) := standardCircleProductChartedSpace L
local instance stockAtlas₀ : ChartedSpace (D₀×((J→ℝ)×(I→Complex))) (ActualGaugeStockSpace I J) :=
  prodChartedSpace D₀ (J→Circle) ((J→ℝ)×(I→Complex)) ((J→ℝ)×(I→Complex))
local instance stockAtlas₁ : ChartedSpace (D₁×((L→ℝ)×(K→Complex))) (ActualGaugeStockSpace K L) :=
  prodChartedSpace D₁ (L→Circle) ((L→ℝ)×(K→Complex)) ((L→ℝ)×(K→Complex))

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Start from a true original common point in two marked charts,
not supplied lifts, a shared corner, or an ambient differential.
One and two active slots use independently chosen integral marks. -/
theorem raw_actualCrossMarkPhysicalWithinDerivative_on_constructed_corner
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart K L ψ μ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (A.lattice i)=A.realBasis i)
    (hR':∀i:K⊕L,realIntegerLatticePoint (A'.lattice i)=A'.realBasis i)
    (b:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (hbμ:∀q∈b.source,μ (b q)=μ q)
    (hbη:∀q∈b.source,Form.pullback (b:M→M) η.form q=η.form q)
    (q:M) (hq:q∈actualOriginalCrossMarkWindow A.affine.nativeChart A'.affine.nativeChart b) :
    let e := A.affine.nativeChart
    let e' := A'.affine.nativeChart
    let c := μ (e (1,0))
    let c' := μ (e' (1,0))
    let U := actualOriginalCrossMarkWindow e e' b
    ∃(g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e b e) (μ∘e))
      (g':ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e' b e') (μ∘e'))
      (S:Finset I) (S':Finset K)
      (p:ActualStockGaugeCornerPhysicalWitness S A.realBasis c
        (actualNativeMarkedTransition e b e) (μ∘e) g.down (μ q))
      (p':ActualStockGaugeCornerPhysicalWitness S' A'.realBasis c'
        (actualNativeMarkedTransition e' b e') (μ∘e') g'.down (μ q))
      (Q:Set V),
        (interior Q).Nonempty ∧ μ q∈Q ∧ Q⊆μ '' U ∧
        (∃O:Set V,IsOpen O ∧ μ q∈O ∧ O∩(μ '' U)⊆Q) ∧
        EqOn p.physicalScalar p'.physicalScalar Q ∧
        EqOn (fderivWithin ℝ p.physicalScalar Q) (fderivWithin ℝ p'.physicalScalar Q) Q := by
  classical
  intro e e' c c' U
  obtain ⟨g,g',hG⟩ := exists_actualOriginalCrossMarkGaugeAgreement ψ η μ hμ A A' b hb hbμ
  let x := e.symm q
  let x' := e'.symm q
  let S : Finset I := Finset.univ.filter (fun i↦x.2.2 i=0)
  let S' : Finset K := Finset.univ.filter (fun i↦x'.2.2 i=0)
  have hMask : ∀i:I,i∈S↔x.2.2 i=0 := by intro i; simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
  have hMask' : ∀i:K,i∈S'↔x'.2.2 i=0 := by intro i; simp only [S',Finset.mem_filter,Finset.mem_univ,true_and]
  have h₀ := actualOriginalGaugeChartWindow_inverse_source e b q hq.1
  have h₁ := actualOriginalGaugeChartWindow_inverse_source e' b q hq.2
  have he₀ : μ (e x)=μ q := congrArg μ (e.right_inv hq.1.1)
  have he₁ : μ (e' x')=μ q := congrArg μ (e'.right_inv hq.2.1)
  obtain ⟨r,hr,ε,hε,ℓ,ha,_⟩ :=
    actualOriginalSymplecticSelfComparison_cornerGeneratingPotential ψ η μ hψ hμ
      A.lattice A.realBasis hR A.isotropy A.characters A.mark A.affine b hb hbμ hbη
      g.native g.native_property g.down g.downstairs S x h₀ hMask
  obtain ⟨r',hr',ε',hε',ℓ',ha',_⟩ :=
    actualOriginalSymplecticSelfComparison_cornerGeneratingPotential ψ η μ hψ hμ
      A'.lattice A'.realBasis hR' A'.isotropy A'.characters A'.mark A'.affine b hb hbμ hbη
      g'.native g'.native_property g'.down g'.downstairs S' x' h₁ hMask'
  change ActualStockCornerGeneratingPotentialData S A.realBasis c (actualNativeMarkedTransition e b e)
    (μ∘e) g.down (μ (e x)) r ε ℓ at ha
  change ActualStockCornerGeneratingPotentialData S' A'.realBasis c' (actualNativeMarkedTransition e' b e')
    (μ∘e') g'.down (μ (e' x')) r' ε' ℓ' at ha'
  rw [he₀] at ha
  rw [he₁] at ha'
  let p : ActualStockGaugeCornerPhysicalWitness S A.realBasis c
      (actualNativeMarkedTransition e b e) (μ∘e) g.down (μ q) := ⟨r,hr,ε,hε,ℓ,ha⟩
  let p' : ActualStockGaugeCornerPhysicalWitness S' A'.realBasis c'
      (actualNativeMarkedTransition e' b e') (μ∘e') g'.down (μ q) := ⟨r',hr',ε',hε',ℓ',ha'⟩
  have hI := actualOriginalMoment_invariant_of_abelian ψ η μ hμ
  obtain ⟨t,_,_,_,_,hInt,hIn,hCommon,_,_,hCover,_,hF,hD⟩ :=
    exists_actualCrossMarkSameAnchorPhysicalGluingInput p p' (mem_image_of_mem μ hq) hG hI hb hR hR'
  exact ⟨g,g',S,S',p,p',actualStockPhysicalPotentialCorner S A.realBasis c (μ q) p.radius t,
    hInt,hIn,hCommon,hCover,hF,hD⟩

#print axioms raw_actualCrossMarkPhysicalWithinDerivative_on_constructed_corner
end RawActualCrossMarkPhysicalAffineDifferential
