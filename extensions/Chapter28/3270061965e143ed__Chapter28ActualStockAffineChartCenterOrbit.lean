import CannasHarness.Chapter28ActualStockAffineChartOrbitFibers
import CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockAffineChartCenterOrbit
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor

variable {J N I K E M S Y:Type} [Fintype J] [Fintype N] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "X" => (L×(Y×S))
local instance nativeAmbientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance nativeAngularAtlas : ChartedSpace (CircleProductModel J) L := standardCircleProductChartedSpace J
local instance nativeMixedAtlas : ChartedSpace (CircleProductModel J×(Y×S)) X :=
  prodChartedSpace (CircleProductModel J) L (Y×S) (Y×S)

/-- The entire zero transverse chart orbit is exactly the orbit
of the actual original full stock action, not merely an orbit
of a supplied finite cover or identity component. -/
theorem actualStockAffineChart_center_eq_fullOrbit
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (γ:ℝ) (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ) :
    range (fun l:L↦C.nativeChart (l,0))=ψ.orbit (C.nativeChart (1,0,0)) := by
  have hJ (l:L) (h:H) : C.nativeChart (l,0,0)=
      ψ.action (actualBookStockFreeMonomial B l*h.val) (C.nativeChart (1,0,0)) := by
    have hh := C.equivariant l h (1,0,0) (C.axis 1)
    have he : (l*(1:L),(0:Y),ρ h (0:S))=(l,0,0) :=
      Prod.ext (mul_one l) (Prod.ext rfl (map_zero (ρ h)))
    change C.nativeChart (l*(1:L),(0:Y),ρ h (0:S))= _ at hh
    rwa [he] at hh
  apply Subset.antisymm
  · rintro _ ⟨l,rfl⟩
    exact ⟨actualBookStockFreeMonomial B l*(1:H).val,(hJ l 1).symm⟩
  · rintro _ ⟨g,rfl⟩
    obtain ⟨l,h,hg⟩ := actualBookFullAmbientFactorization B R hR H χ κ hMark g
    exact ⟨l,(hJ l h).trans (congrArg (fun a:G↦ψ.action a (C.nativeChart (1,0,0))) hg)⟩

/-- Genuine full-stock stability of the old original native chart
image, using the actual factorization rather than assuming a
saturated reduction model. -/
theorem actualStockAffineChart_target_fullInvariant
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (γ:ℝ) (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ) :
    ∀g:G,∀p∈C.nativeChart.target,ψ.action g p∈C.nativeChart.target := by
  intro g p hp
  obtain ⟨l,h,hg⟩ := actualBookFullAmbientFactorization B R hR H χ κ hMark g
  let u := C.nativeChart.symm p
  have hu : u∈C.nativeChart.source := C.nativeChart.symm.map_source hp
  have hQ := C.nativeChart.map_source (C.stable l h u hu)
  have he := C.equivariant l h u hu
  have hRinv : C.nativeChart u=p := C.nativeChart.right_inv hp
  rw [hg,hRinv] at he
  exact he ▸ hQ

#print axioms actualStockAffineChart_center_eq_fullOrbit
#print axioms actualStockAffineChart_target_fullInvariant
end CannasHarness.Chapter28ActualStockAffineChartCenterOrbit
