import CannasHarness.Chapter28ActualWholeMarkedRestrictedPairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualCommonAmbientMarkedMoser
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube
open CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison
open CannasHarness.Chapter28ActualWholeMarkedRestrictedPairing
open CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph
open CannasHarness.Chapter28ActualMarkedOriginalMoserFlow

variable {D Y L E F M N H T : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [CompactSpace L] [T2Space L]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IP" => (𝓘(ℝ,D).prod 𝓘(ℝ,Y))
local notation "IF" => 𝓘(ℝ,D×Y)
local notation "IM" => 𝓘(ℝ,E)
local instance actualRestrictedProductAtlas (A : Opens Y) : ChartedSpace (D×Y) (L×A) :=
  prodChartedSpace D L Y A
local notation "IN" => 𝓘(ℝ,F)

local instance actualRestrictedProductManifold (A : Opens Y) : IsManifold 𝓘(ℝ,D×Y) ∞ (L×A) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,D)) (I':=𝓘(ℝ,Y)) (n:=∞) L A

/-- The two actual ambient native marked tubes, on not-necessarily
equal domains, give an actual common invariant convex window and
its native relative Moser equivalence. The input tensor test uses a
complete original frame at the zero orbit. The common source, form
agreement on its zero orbit, full native flow and inverse, and
off-orbit endpoint pullback are all conclusions. -/
theorem exists_actualCommonAmbientMarkedMoser
    (e₀ : PartialDiffeomorph IP IM (L×Y) M ∞)
    (e₁ : PartialDiffeomorph IP IN (L×Y) N ∞)
    (hz : ∀ g:L,(g,(0:Y))∈e₀.source∩e₁.source)
    (R : H→*(Y≃L[ℝ]Y)) (hR : Continuous (fun h : H↦(R h).toContinuousLinearMap))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (a₀ : L→H→M→M) (a₁ : L→H→N→N)
    (hS₀ : ∀ l g,ContMDiff IM IM ∞ (a₀ l g)) (hS₁ : ∀ l g,ContMDiff IN IN ∞ (a₁ l g))
    (hP₀ : ∀ l g,Form.pullback (E:=E) (F:=E) (a₀ l g) ω₀.form=ω₀.form)
    (hP₁ : ∀ l g,Form.pullback (E:=F) (F:=F) (a₁ l g) ω₁.form=ω₁.form)
    (hE₀ : ∀ (l : L)(h : H)(x : L×Y),x∈e₀.source→e₀ (l*x.1,R h x.2)=a₀ l h (e₀ x))
    (hE₁ : ∀ (l : L)(h : H)(x : L×Y),x∈e₁.source→e₁ (l*x.1,R h x.2)=a₁ l h (e₁ x))
    (Read : L→T→(D×Y)) (hSur : ∀ g,Surjective (Read g))
    (hPair : ∀ (g : L)(a b : T),
      let p := (g,(0:Y))
      let d₀ : (D×Y)→L[ℝ]E := mfderiv IP IM (e₀:L×Y→M) p
      let d₁ : (D×Y)→L[ℝ]F := mfderiv IP IN (e₁:L×Y→N) p
      Form.eval₂ ω₁.form (e₁ p) (d₁ (Read g a)) (d₁ (Read g b))=
        Form.eval₂ ω₀.form (e₀ p) (d₀ (Read g a)) (d₀ (Read g b))) :
    ∃ (A : Opens Y) (z : A) (hInv : ∀ h:H,MapsTo (R h) A A),
      z.val=0 ∧ Convex ℝ (A:Set Y) ∧
      (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e₀.source ∧
      (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e₁.source ∧
      ∃ C : PartialDiffeomorph IF IF (L×A) (L×A) ∞,
        (∀ l:L,(l,z)∈C.source ∧ C (l,z)=(l,z)) ∧
        (∀ (l : L)(h : H),
          let a := actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h
          MapsTo a C.source C.source ∧ MapsTo a C.target C.target ∧ EqOn (C ∘ a) (a ∘ C) C.source) ∧
        ∀ x∈C.source,
          Form.pullback (E:=D×Y) (F:=F) (fun y : L×A↦e₁ ((C y).1,(C y).2.val)) ω₁.form x=
            Form.pullback (E:=D×Y) (F:=E) (fun y : L×A↦e₀ (y.1,y.2.val)) ω₀.form x := by
  obtain ⟨A,h0,hConv,hInv,hA₀,hA₁,_f₀,_f₁,_hF⟩ :=
    exists_actualCommonMarkedConvexComparisonTube e₀ e₁ hz R hR
  let z : A := ⟨0,h0⟩
  let f₀ := actualMarkedProductTubeDiffeomorph e₀ A hA₀
  let f₁ := actualMarkedProductTubeDiffeomorph e₁ A hA₁
  have e0 (l : L)(h : H)(x : L×A) :
      (f₀ (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h x):M)=a₀ l h (f₀ x) :=
    hE₀ l h (x.1,x.2.val) (hA₀ ⟨mem_univ _,x.2.property⟩)
  have e1 (l : L)(h : H)(x : L×A) :
      (f₁ (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h x):N)=a₁ l h (f₁ x) :=
    hE₁ l h (x.1,x.2.val) (hA₁ ⟨mem_univ _,x.2.property⟩)
  have hMatch := actualWholeMarkedRestrictedPairing e₀ e₁ A hA₀ hA₁ ω₀ ω₁ z Read hSur hPair
  obtain ⟨C,hCZ,hCI,hCForm⟩ := exists_actualTwoChartMarkedRelativeComparison A R hR hInv hConv z rfl
    _ _ f₀ f₁ ω₀ ω₁ a₀ a₁ hS₀ hS₁ hP₀ hP₁ e0 e1 hMatch
  exact ⟨A,z,hInv,rfl,hConv,hA₀,hA₁,C,hCZ,hCI,hCForm⟩

end CannasHarness.Chapter28ActualCommonAmbientMarkedMoser
