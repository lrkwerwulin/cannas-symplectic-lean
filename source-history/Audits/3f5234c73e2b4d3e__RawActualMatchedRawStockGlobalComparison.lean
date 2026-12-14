import CannasHarness.Chapter28ActualMatchedRawStockGlobalComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualMatchedRawStockGlobalComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualRawMarkedTubeComparison
open CannasHarness.Chapter28ActualUnitStockCenterGermAtlas
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualMatchedRawStockPairAt
open CannasHarness.Chapter28ActualMatchedRawStockNativeCover
open CannasHarness.Chapter28ActualMatchedRawStockGlobalComparison

variable {E F M P Y₀ Y₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [FiniteDimensional ℝ Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [FiniteDimensional ℝ Y₁]
local notation "N" => Fin 3
local notation "I" => Fin 2
local notation "J" => Fin 1
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Two collapsed slots and a separate free direction in each
original raw tube. This test supplies actual raw pairings and
one common true integral mark, not charts already normalized,
or any actual saturated comparison arrow. -/
theorem raw_rankThree_twoLiteralRawTubes_produceCenter_and_saturatedComparison
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (B : Basis (I ⊕ J) ℤ (N → ℤ)) (R : Basis (I ⊕ J) ℝ (N → ℝ))
    (hR : ∀ k, realIntegerLatticePoint (B k) = R k)
    (H : Subgroup G) (χ : H ≃* (I → Circle))
    (hMark : ∀ t : I → Circle, (χ.symm t).val =
      integerTorusHom (fun n i ↦ B (Sum.inl i) n) t)
    (A₀ : ActualRawMarkedStockTube (Y:=Y₀) B R ψ Ω)
    (A₁ : ActualRawMarkedStockTube (Y:=Y₁) B R φ ζ)
    (hSame : μ (A₀.chart (1,0)) = ν (A₁.chart (1,0)))
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ActualNativeUnitStockCenter φ ν (A₁.chart (1,0)) ∧
      ∃ O : Set V, ∃ e : T, IsOpen O ∧ ν (A₁.chart (1,0)) ∈ O ∧
        e.source = μ ⁻¹' O ∧ e.target = ν ⁻¹' O ∧
        (∀ g : G, ∀ x ∈ e.source, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x ∈ e.source, ν (e x) = μ x ∧ Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  let p := ActualMatchedRawStockPairAt.ofTubes B R hR H χ hMark A₀ A₁ hSame
  have hh := p.normalizedTargetCenter ψ Ω μ φ ζ ν hφ hν
  obtain ⟨O,e,hq,he⟩ :=
    CannasHarness.Chapter28ActualMatchedRawStockNativeCover.ActualMatchedRawStockPairAt.exists_nativeSaturatedComparison
      ψ Ω μ hψ hμ φ ζ ν hφ hν p hConn₀ hConn₁
  exact ⟨hh,O,e,he.window_open,hq,he.source_eq,he.target_eq,fun g x hx ↦ (he.action_source g x hx).2,
    fun x hx ↦ ⟨he.physical_moment x hx,he.physical_form x hx⟩⟩

variable [PreconnectedSpace M]

/-- True original full comparison from all-point matched raw
tubes, without even supplied equality of ranges or a cover of
the source. Its pullback equality is tested on arbitrary pairs
of original native tangent vectors. -/
theorem raw_rankThree_globalRawPairs_trueNativeTensor_and_inverse
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    (hPair : ∀ y : P, ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν y)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    range μ = range ν ∧
      ∃ e : T, (∀ x : M, e.symm (e x) = x ∧ ν (e x) = μ x) ∧
        (∀ y : P, e (e.symm y) = y) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        ∀ (x : M) (u v : TangentSpace 𝓘(ℝ,E) x),
          let d := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (e : M → P) x
          Form.eval₂ ζ.form (e x) (d u) (d v) = Form.eval₂ Ω.form x u v := by
  obtain ⟨heq,e,hs,ht,hm,hG,hForm⟩ := exists_actualNativeFullComparison_ofMatchedRawStockTubes
    ψ Ω μ hψ hμ φ ζ ν hφ hν (isPreconnected_range hμ.smooth.continuous) hP hi hPair hConn₀ hConn₁
  refine ⟨heq,e,fun x ↦ ⟨e.left_inv (hs.symm ▸ mem_univ x),hm x⟩,
    (fun y ↦ e.right_inv (ht.symm ▸ mem_univ y)),hG,?_⟩
  intro x u v d
  have hh := congrArg (fun B : E [⋀^Fin 2]→L[ℝ]ℝ ↦ B ![u,v]) (hForm x)
  have hV : ![d u,d v] = d ∘ ![u,v] := by
    funext i
    fin_cases i <;> rfl
  change (ζ.form (e x)) ![d u,d v] = Ω.form x ![u,v]
  rw [hV]
  exact hh

#print axioms raw_rankThree_twoLiteralRawTubes_produceCenter_and_saturatedComparison
#print axioms raw_rankThree_globalRawPairs_trueNativeTensor_and_inverse
end RawActualMatchedRawStockGlobalComparison
