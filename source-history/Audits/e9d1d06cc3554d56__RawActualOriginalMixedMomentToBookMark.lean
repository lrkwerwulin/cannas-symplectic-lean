import CannasHarness.Chapter28ActualOriginalMixedMomentToBookMark

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff BigOperators
namespace RawActualOriginalMixedMomentToBookMark
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter28ActualStockActiveLineFromNativeMax
open CannasHarness.Chapter28ActualMixedOrbitCenterSaturation
open CannasHarness.Chapter28ActualOriginalMixedMomentToBookMark
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
local instance stockAtlas : ChartedSpace (CircleProductModel Unit) (Unit→Circle) :=
  standardCircleProductChartedSpace Unit
local instance stockLie : LieGroup 𝓘(ℝ,CircleProductModel Unit) ∞ (Unit→Circle) :=
  standardCircleProductLieGroup Unit
local instance clockAtlas : ChartedSpace (CircleProductModel (Fin 1)) (Fin 1→Circle) :=
  standardCircleProductChartedSpace (Fin 1)
local instance clockLie : LieGroup 𝓘(ℝ,CircleProductModel (Fin 1)) ∞ (Fin 1→Circle) :=
  standardCircleProductLieGroup (Fin 1)

variable (ψ : SmoothAction (CircleProductModel Unit) (Unit→Circle) E M)
  (Ω : SymplecticForm E M)
  (μ : M→(CircleProductModel Unit)→L[ℝ]ℝ)
  (hμ : IsMomentMap ψ Ω μ) (p:M)
variable (normal:A→(Unit→ℝ)) (bound:A→ℝ) (rows:Finset A)
variable (hImage:range (actualStockMarkedMomentCovector μ)=finiteHalfspacePolytope normal bound rows)
variable (hConn:IsPreconnected (μ ⁻¹' {μ p}))
variable (C:OpenPartialHomeomorph (SignedCell Unit (Fin 0) Unit) M)
variable (hAxis:∀ g:Unit,actualCenterAxis (J:=Fin 0) (K:=Unit) g∈C.source)
variable (hCenter:∀g:Unit,C (actualCenterAxis (J:=Fin 0) (K:=Unit) g)=p)
variable (hWeight:∀ z∈C.source,∀a:Unit→ℤ,
    actualStockMarkedMomentCovector μ (C z) (realIntegerLatticePoint a)-
      actualStockMarkedMomentCovector μ p (realIntegerLatticePoint a)=
      -(Real.pi*(a ():ℝ)*Complex.normSq (z.2.2 ())))

local notation "S" => (fun (a:Unit→ℤ)↦
  restrictedMoment (D':=CircleProductModel (Fin 1)) μ (actualStockIntegerCircle a))
local notation "X" => actualStockCirclePeriodGenerator

include hμ hImage hConn hAxis hCenter hWeight in
/-- Original native stock-circle Hamiltonian from a true one-weight
center chart, with the actual period-one π normalization. Global
signed support is the output for every signed integer multiple. -/
theorem raw_native_single_weight_periodOne_iff (a:Unit→ℤ) :
    (∀q:M,S a q X≤S a p X)↔0≤a () := by
  let r : Unit→*(Unit→Circle) := 1
  have hCent (g:Unit) :
      C (actualCenterAxis (J:=Fin 0) (K:=Unit) g)=ψ.action (r g) p := by
    rw [hCenter]
    exact (ψ.one p).symm
  have h := actualOriginalNativeMixed_signedSupport ψ Ω μ hμ p
    (LinearMap.id : (Unit→ℤ)→ₗ[ℤ](Unit→ℤ))
    normal bound rows hImage hConn C r hAxis hCent
    (fun j:Fin 0↦Fin.elim0 j) Real.pi Real.pi_pos (fun _ _ j↦Fin.elim0 j)
    (fun z hz b↦by simpa only [LinearMap.id_apply,Fintype.sum_unique,mul_assoc] using hWeight z hz b) a
  exact h.trans ⟨fun h0↦h0 (),fun h0 i↦by cases i;exact h0⟩

end RawActualOriginalMixedMomentToBookMark

#print axioms CannasHarness.Chapter28ActualOriginalMixedMomentToBookMark.actualOriginalNativeMixed_signedSupport
#print axioms CannasHarness.Chapter28ActualOriginalMixedMomentToBookMark.actualOriginalNativeMixed_bookActiveMark
#print axioms RawActualOriginalMixedMomentToBookMark.raw_native_single_weight_periodOne_iff

