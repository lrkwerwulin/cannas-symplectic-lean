import CannasHarness.Chapter28ActualMarkedAmbientSource
import CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualWholeMarkedRestrictedPairing
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMarkedAmbientSource
open CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube
open CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage
open CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison

variable {D Y L E M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace D L] [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iʸ" => 𝓘(ℝ,Y)
local notation "IP" => (Iᴸ.prod Iʸ)
local notation "IM" => 𝓘(ℝ,E)
local instance actualRestrictedProductAtlas (A : Opens Y) : ChartedSpace (D×Y) (L×A) :=
  prodChartedSpace D L Y A

/-- The exact product restriction does not change the full native jet
of the original chart, with the original tangent models. -/
theorem actualMarkedProductTube_jet (e : PartialDiffeomorph IP IM (L×Y) M ∞)
    (A : Opens Y) (hA : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source)
    (x : L×A) :
    (mfderiv IP IM (fun y : L×A↦(actualMarkedProductTubeDiffeomorph e A hA y:M)) x :
      (D×Y)→L[ℝ]E)=
    (mfderiv IP IM (e:L×Y→M) (x.1,x.2.val):(D×Y)→L[ℝ]E) := by
  let j := actualMarkedAmbientSourceInclusion (L:=L) A
  let f : L×A→M := fun y↦(actualMarkedProductTubeDiffeomorph e A hA y:M)
  let d : (D×Y)→L[ℝ]E := mfderiv IP IM (e:L×Y→M) (j x)
  let p : (D×Y)→L[ℝ](D×Y) := mfderiv IP IP j x
  have hF : f=(e:L×Y→M)∘j := funext (actualMarkedProductTubeDiffeomorph_apply e A hA)
  have hJ : p=ContinuousLinearMap.id ℝ (D×Y) := actualMarkedAmbientSourceInclusion_jet (D:=D) A x
  have hh : (mfderiv IP IM ((e:L×Y→M)∘j) x : (D×Y)→L[ℝ]E)=d.comp p :=
    mfderiv_comp x (e.mdifferentiableAt (by simp) (hA ⟨mem_univ _,x.2.property⟩))
      ((actualMarkedAmbientSourceInclusion_smooth (L:=L) A).mdifferentiableAt (by simp))
  change (mfderiv IP IM f x : (D×Y)→L[ℝ]E)=d
  rw [hF]
  exact hh.trans ((congrArg (fun J0 : (D×Y)→L[ℝ](D×Y)↦d.comp J0) hJ).trans (ContinuousLinearMap.comp_id d))

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E]
  [Group L] [LieGroup 𝓘(ℝ,D) ∞ L] [IsManifold 𝓘(ℝ,E) ∞ M]

local instance actualRestrictedProductManifold (A : Opens Y) : IsManifold 𝓘(ℝ,D×Y) ∞ (L×A) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,D)) (I':=𝓘(ℝ,Y)) (n:=∞) L A

/-- Native tensor readout of the actual restricted symplectic form:
both arbitrary ambient tangent arguments take the original jet. -/
theorem actualMarkedProductTube_form_eval (e : PartialDiffeomorph IP IM (L×Y) M ∞)
    (A : Opens Y) (hA : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source)
    (Ω : SymplecticForm E M) (x : L×A) (u v : D×Y) :
    let U := actualPartialDiffeomorphOpenImage e _ hA
    let F := actualMarkedProductTubeDiffeomorph e A hA
    let w := actualMarkedOpenChartSymplecticForm A U F Ω
    let d : (D×Y)→L[ℝ]E := mfderiv IP IM (e:L×Y→M) (x.1,x.2.val)
    Form.eval₂ w.form x u v=Form.eval₂ Ω.form (e (x.1,x.2.val)) (d u) (d v) := by
  let F := actualMarkedProductTubeDiffeomorph e A hA
  let f : L×A→M := fun y↦(F y:M)
  let d : (D×Y)→L[ℝ]E := mfderiv IP IM (e:L×Y→M) (x.1,x.2.val)
  let p : (D×Y)→L[ℝ]E := mfderiv 𝓘(ℝ,D×Y) IM f x
  have h : p=d := by
    change (mfderiv 𝓘(ℝ,D×Y) IM f x : (D×Y)→L[ℝ]E)=d
    rw [modelWithCornersSelf_prod]
    exact actualMarkedProductTube_jet e A hA x
  change Ω.form (f x) (fun i↦p (![u,v] i))=Ω.form (e (x.1,x.2.val)) ![d u,d v]
  rw [h]
  have hVec : (fun i↦d (![u,v] i))=![d u,d v] := by
    funext i;fin_cases i <;> rfl
  exact congrArg (Ω.form (f x)) hVec

variable {F N T : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- A shared full frame checks equality of the actual restricted
ambient tensors on the whole zero orbit. It suffices to check the
native tensor values on the true complete original frame; this is
not a comparison only along the orbit or only along the slice. -/
theorem actualWholeMarkedRestrictedPairing (e₀ : PartialDiffeomorph IP IM (L×Y) M ∞)
    (e₁ : PartialDiffeomorph IP 𝓘(ℝ,F) (L×Y) N ∞)
    (A : Opens Y) (hA₀ : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e₀.source)
    (hA₁ : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e₁.source)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N) (z : A)
    (Read : L→T→(D×Y)) (hSur : ∀ g,Surjective (Read g))
    (hPair : ∀ (g : L)(a b : T),
      let q := (g,z.val)
      let d₀ : (D×Y)→L[ℝ]E := mfderiv IP IM (e₀:L×Y→M) q
      let d₁ : (D×Y)→L[ℝ]F := mfderiv IP 𝓘(ℝ,F) (e₁:L×Y→N) q
      Form.eval₂ ω₁.form (e₁ q) (d₁ (Read g a)) (d₁ (Read g b))=
        Form.eval₂ ω₀.form (e₀ q) (d₀ (Read g a)) (d₀ (Read g b))) :
    ∀ g : L,
      (actualMarkedOpenChartSymplecticForm A _ (actualMarkedProductTubeDiffeomorph e₁ A hA₁) ω₁).form (g,z)=
      (actualMarkedOpenChartSymplecticForm A _ (actualMarkedProductTubeDiffeomorph e₀ A hA₀) ω₀).form (g,z) := by
  intro g
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : ![v 0,v 1]=v := by funext i; fin_cases i <;> rfl
  rw [←hv]
  obtain ⟨a,ha⟩ := hSur g (v 0)
  obtain ⟨b,hb⟩ := hSur g (v 1)
  rw [←ha,←hb]
  change Form.eval₂ (actualMarkedOpenChartSymplecticForm A _ (actualMarkedProductTubeDiffeomorph e₁ A hA₁) ω₁).form
      (g,z) (Read g a) (Read g b)=
    Form.eval₂ (actualMarkedOpenChartSymplecticForm A _ (actualMarkedProductTubeDiffeomorph e₀ A hA₀) ω₀).form
      (g,z) (Read g a) (Read g b)
  rw [actualMarkedProductTube_form_eval e₁ A hA₁,actualMarkedProductTube_form_eval e₀ A hA₀]
  exact hPair g a b

end CannasHarness.Chapter28ActualWholeMarkedRestrictedPairing
