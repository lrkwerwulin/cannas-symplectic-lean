import CannasHarness.Chapter28ActualUnitStockCenterGermAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualRepeatedStockPhysicalGerm
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeLocalGermReadout
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualRepeatedStockPhysicalGerm
open CannasHarness.Chapter28ActualUnitStockCenterGermAtlas

variable {E F M P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "N" => Fin 3
local notation "I" => Fin 1
local notation "J" => Fin 2
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "Dₗ" => CircleProductModel J
local notation "L" => (J → Circle)
local notation "Y" => (J → ℝ)
local notation "W" => (I → ℂ)
local notation "X" => (L × (Y × W))
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N
local instance freeAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (Dₗ × (Y × W)) X := prodChartedSpace Dₗ L (Y × W) (Y × W)

/-- One actually collapsed slot and two actual free angular
directions. The local reading holds for every original point
over the small moment window, not merely the chosen orbit
representative or the positive dense stratum. -/
theorem raw_rankThree_oneActiveStockGerm_readsFullSmallPreimage
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    (S : ActualNativeComparisonAtlas (Fin 3) ψ.action φ.action μ ν Ω.form ζ.form)
    (B : Basis (I ⊕ J) ℤ (N → ℤ)) (R : Basis (I ⊕ J) ℝ (N → ℝ))
    (hR : ∀ k, realIntegerLatticePoint (B k) = R k)
    (H : Subgroup G) (χ : H ≃* (I → Circle))
    (hMark : ∀ t : I → Circle, (χ.symm t).val =
      integerTorusHom (fun n i ↦ B (Sum.inl i) n) t)
    (A : ActualStockMixedAffineChart Y B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 φ ν)
    (hConn : IsPreconnected (ν ⁻¹' ({ν (A.nativeChart (1,0))} : Set V)))
    (hq : ν (A.nativeChart (1,0)) ∈ S.windows 0 ∩ S.windows 2) :
    ∃ U : Set V, ∃ f : V → ℝ, ∃ C : G,
      IsOpen U ∧ ν (A.nativeChart (1,0)) ∈ U ∧ U ⊆ S.windows 0 ∩ S.windows 2 ∧
      ContDiffOn ℝ ∞ f (range ν ∩ U) ∧
      ∀ y : P, ν y ∈ U → actualNativePhysicalGaugeMap φ ν (range ν ∩ U) f C y = S.transition 0 2 y := by
  obtain ⟨K⟩ := exists_actualRepeatedStockPhysicalGerm ψ Ω μ φ ζ ν hφ hν hP hi S 0 2
    B R hR H χ hMark A hConn hq
  exact ⟨K.window,K.scalar,K.constant,K.window_open,K.anchor,K.parent,K.smooth,
    fun y hy ↦ K.reads (show y ∈ ν ⁻¹' K.window from hy)⟩

/-- Two originals in a compact simply specified fiber scope:
no input reads, compatible potentials or global correction.
The normalized true target charts and saturated comparison
cover remain explicit. -/
theorem raw_rankThree_globalOriginalComparison_fromStockCenters
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    (S : ActualNativeComparisonAtlas (Fin 4) ψ.action φ.action μ ν Ω.form ζ.form)
    (hCover : range ν ⊆ ⋃ i, S.windows i) (hRange : range μ ⊆ range ν)
    (hCenter : ∀ y : P, ActualNativeUnitStockCenter φ ν y)
    (hConn : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ∃ e : T, (∀ x : M, e.symm (e x) = x ∧ ν (e x) = μ x) ∧
      (∀ y : P, e (e.symm y) = y) ∧
      (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
      (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  obtain ⟨e,hs,ht,hm,ha,hf⟩ :=
    exists_actualNativeFullPhysicalComparison_ofUnitStockCenters
      ψ Ω μ φ ζ ν hφ hν hP hi S hCover hRange hCenter hConn
  exact ⟨e,fun x ↦ ⟨e.left_inv (hs.symm ▸ mem_univ x),hm x⟩,
    (fun y ↦ e.right_inv (ht.symm ▸ mem_univ y)),ha,hf⟩

#print axioms raw_rankThree_oneActiveStockGerm_readsFullSmallPreimage
#print axioms raw_rankThree_globalOriginalComparison_fromStockCenters
end RawActualRepeatedStockPhysicalGerm
