import CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
import CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
import CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOriginalStockHamiltonianSignedTube
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
open CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
open CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet
open CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J E M : Type} {n : ℕ} [Fintype I] [Fintype J] [DecidableEq (I⊕J)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (Fin n→Circle)
local notation "Gₗ" => (I→Circle)
local notation "Gᵣ" => (J→Circle)
local notation "Dₗ" => (CircleProductModel I)
local notation "Dᵣ" => (CircleProductModel J)
local notation "D₀" => (CircleProductModel (Fin n))
local notation "IM" => 𝓘(ℝ,E)
local instance chartL : ChartedSpace Dₗ Gₗ := standardCircleProductChartedSpace I
local instance chartR : ChartedSpace Dᵣ Gᵣ := standardCircleProductChartedSpace J
local instance chartG : ChartedSpace D₀ G := standardCircleProductChartedSpace (Fin n)
local instance lieL : LieGroup 𝓘(ℝ,Dₗ) ∞ Gₗ := standardCircleProductLieGroup I

/-- From the actual original stock Hamiltonian action and its exact
full-stabilizer lattice marking, construct the real marked tube and
its signed whole zero-orbit tensor. No chart jet, transverse model
action, bilinear comparison or separate Hamiltonian is supplied. -/
theorem exists_actualOriginalStockHamiltonianSignedTube
    (basis : Basis (I⊕J) ℤ (Fin n→ℤ)) (φ : SmoothAction D₀ G E M)
    (Ω : SymplecticForm E M) (μ : M→D₀→L[ℝ]ℝ)
    (hs : φ.IsSymplectic Ω) (hm : IsMomentMap φ Ω μ) (p : M)
    (hH : range (actualOriginalStockLeftMark basis)=(φ.stabilizer p:Set G)) :
    let a := actualOriginalStockMarkedLeftAction basis φ
    let c := actualOriginalStockMarkedRightAction basis φ
    let hp := actualOriginalStockMarkedLeftAction_fixed basis φ p hH
    let β := actualOriginalMomentBilinear Ω.form
    let hn := actualOriginalMomentBilinear_nondegenerate Ω p
    let O := actualMarkedOrbitJet c p
    ∃ (W T : Submodule ℝ E) (hT : IsCompl T ((β p).orthogonal O.toLinearMap.range))
      (hDis : Disjoint T W) (hO : Injective O),
      O.toLinearMap.range⊔W=(β p).orthogonal O.toLinearMap.range ∧
      ((β p).restrict W).Nondegenerate ∧
      (∀ (b : Gₗ)(w : W),fixedTangentRepresentation a p hp b w.val∈W) ∧
      (∀ (b : Gₗ)(t : T),fixedTangentRepresentation a p hp b t.val=t.val) ∧
      ActualMarkedWholeOrbitSignedTube (K:=J) a c p hp β hn W T hT hDis hO := by
  let a := actualOriginalStockMarkedLeftAction basis φ
  let c := actualOriginalStockMarkedRightAction basis φ
  let hp := actualOriginalStockMarkedLeftAction_fixed basis φ p hH
  let β := actualOriginalMomentBilinear Ω.form
  let H : Dᵣ→M→ℝ := actualOriginalMarkedHamiltonian (C:=Dᵣ) (actualOriginalStockRightMark basis) μ
  have hB (b : Gₗ) (u v : E) :
      β p (fixedTangentRepresentation a p hp b u) (fixedTangentRepresentation a p hp b v)=β p u v := by
    have h := actualOriginalMomentBilinear_preserved Ω.form (a.action b)
      (hs (actualOriginalStockLeftMark basis b)) p u v
    change β (a.action b p) (fixedTangentRepresentation a p hp b u)
      (fixedTangentRepresentation a p hp b v)=β p u v at h
    rwa [hp b] at h
  have hS (v : Dᵣ) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (H v) :=
    actualOriginalMarkedHamiltonian_smooth φ (actualOriginalStockRightMark basis) Ω μ hm v
  have hI (v : Dᵣ)(l : Gᵣ) : H v (c.action l p)=H v p :=
    congrArg (fun (η : D₀→L[ℝ]ℝ) ↦ η ((actualOriginalMarkJet (actualOriginalStockRightMark basis) : Dᵣ→D₀) v))
      (actualOriginalMoment_isInvariant φ Ω μ hm (actualOriginalStockRightMark basis l) p)
  have hHam (v : Dᵣ)(u : E) :
      (mfderiv IM 𝓘(ℝ,ℝ) (H v) p : E→L[ℝ]ℝ) u=
        β p (actualMarkedOrbitJet c p v) u :=
    actualOriginalMarkedHamiltonian_eq φ (actualOriginalStockRightMark basis)
      (actualOriginalStockRightMark_smooth basis) Ω μ hm v p u
  have hL (l : Gᵣ)(m : M)(u v : E) :
      let J0 : E→L[ℝ]E := mfderiv IM IM (c.action l) m
      β (c.action l m) (J0 u) (J0 v)=β m u v :=
    actualOriginalMomentBilinear_preserved Ω.form (c.action l)
      (hs (actualOriginalStockRightMark basis l)) m u v
  exact exists_actualMarkedOriginalWholeOrbitSignedTube a c p hp β
    (actualOriginalMomentBilinear_nondegenerate Ω p) (actualOriginalMomentBilinear_alt Ω.form p)
    (actualOriginalStockMarkedActions_commute basis φ)
    (actualOriginalStockMarkedRightOrbit_injective basis φ p hH) hB H hS hI hHam hL

end CannasHarness.Chapter28ActualOriginalStockHamiltonianSignedTube
