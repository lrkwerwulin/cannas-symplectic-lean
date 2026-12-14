import CannasHarness.Chapter28ActualUnmarkedPrimitiveWeightRate
import CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveLocalMaximum
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveToricPhase
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualUnmarkedPrimitiveChartDifferential
open CannasHarness.Chapter28ActualUnmarkedPrimitiveWeightRate
open CannasHarness.Chapter28ActualPrimitiveMovingPlane
open CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximum

variable {K N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- For exactly the original monomial inverse and native weight
basis, the calibrated primitive moments really achieve local
maxima on a shared actual Bochner chart. Equality on a genuine
neighborhood is exactly vanishing of the one moving coordinate.
No initial ambient basis or hypothesis of a local maximum. -/
theorem actualOriginalUnmarkedPrimitiveMoment_local_maximum
    [Fintype K] (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (χ : (ψ.stabilizer p) ≃ₜ* T)
    (hInv : ∀ t : T, (χ.symm t).val = actualIntegerArrayMonomial a t)
    (Ω : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hω : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W)
    (hB : P.B = (actualNativeOrbitBilinear Ω.form p).restrict S.W) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    ∀ b : Basis K ℂ S.W,
      (∀ (t : T) (j : K), (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E)
        (b j).val = ((t j : ℂ) • b j).val) →
      ∃ e : PartialDiffeomorph Iₘ Iₘ M E ∞, p ∈ e.source ∧ e p = 0 ∧ e.symm 0 = p ∧
        (∀ q ∈ e.source, ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) q ∈ e.source ∧
          e (ψ.action (actualIntegerArrayMonomial a t) q) =
            (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E) (e q)) ∧
        ∀ k : K,
          let m := fun q : M ↦ μ q (actualUnmarkedPrimitiveAmbientVelocity a k)
          ∃ (c : E →L[ℝ] ℂ) (A : ℂ →L[ℝ] E) (V : Set M),
            (∀ z : ℂ, A z = (z • b k : S.W).val) ∧ (∀ z : ℂ, c (A z) = z) ∧
            IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧ IsLocalMax m p ∧
            ∀ q ∈ V, m q = m p ↔ c (e q) = 0 := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  intro b hb
  let B := actualNativeOrbitBilinear Ω.form p
  let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
  have hCZ : IsCompl S.W Z := actualSymplecticSummand_isCompl_ortho
    B (actualNativeOrbitBilinear_alt Ω.form p).isRefl S.W S.slice_form_nondegenerate
  have hp (t : T) : ψ.action (actualIntegerArrayMonomial a t) p = p := by
    rw [← hInv t]
    exact (χ.symm t).property
  obtain ⟨e,hpE,he0,hBase,-,hJet,hEquiv⟩ := exists_actualUnmarkedMonomialBochnerChart ψ p a hp
  have h0 : (0 : E) ∈ e.target := he0 ▸ e.map_source hpE
  have hRates := actualUnmarkedPrimitiveCircleLinearization_weight_lines ψ p a hp χ hInv Ω S P b hb
  refine ⟨e,hpE,he0,hBase,hEquiv,?_⟩
  intro k
  let Y := actualUnmarkedPrimitiveCircleLinearization ψ p a k
  let m := fun q : M ↦ μ q (actualUnmarkedPrimitiveAmbientVelocity a k)
  let f := fun y : E ↦ m (e.symm y)
  have hZ (x : E) (hx : x ∈ Z) : Y x = 0 :=
    actualUnmarkedPrimitiveCircleLinearization_zero_on_sliceOrthogonal ψ p a hp Ω S hω k x hx
  obtain ⟨c,A,hA,hCA,hY⟩ :=
    exists_actualPrimitiveMovingPlane S.W Z hCZ P Y hZ b k (hRates k).1 (hRates k).2
  have hPos : 0 < Form.eval₂ Ω.form p (A 1) (A Complex.I) := by
    rw [hA,hA,one_smul,nativeJComplex_I_smul,←actualNativeOrbitBilinear_eval]
    change 0 < (B.restrict S.W) (b k) (P.J (b k))
    rw [←hB]
    exact P.compatible_positive (b k) (b.ne_zero k)
  have hS : ContMDiff Iₘ Iᵣ ∞ m := hμ.smooth.clm_apply contMDiff_const
  have hF : ContDiffOn ℝ ∞ f e.target :=
    (hS.comp_contMDiffOn e.contMDiffOn_invFun).contDiffOn
  have hDf (y : E) (hy : y ∈ e.target) : DifferentiableAt ℝ f y :=
    (hF.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hE (y : E) (hy : y ∈ e.target) (w : E) : fderiv ℝ f y w =
      (Form.pullback (E := E) e.symm Ω.form y) ![(2*Real.pi) • A (Complex.I*c y),w] := by
    have hh := actualUnmarkedPrimitive_chart_moment_differential ψ p a hp Ω μ hμ e
      (fun q hq t ↦ (hEquiv q hq t).2) k y hy w
    change fderiv ℝ f y w = (Form.pullback (E := E) e.symm Ω.form y) ![Y y,w] at hh
    rwa [hY] at hh
  obtain ⟨U,hU,hU0,-,hMax⟩ :=
    actualPolarPlaneHeight_local_neighborhood Ω e h0 p hBase hJet f hDf c A hCA hPos hE
  let V := e.source ∩ e ⁻¹' U
  have hV : IsOpen V := e.toOpenPartialHomeomorph.isOpen_inter_preimage hU
  have hpV : p ∈ V := by
    refine ⟨hpE,?_⟩
    change e p ∈ U
    rwa [he0]
  have hFn (q : M) (hq : q ∈ V) : f (e q) = m q := congrArg m (e.left_inv hq.1)
  have h0m : f 0 = m p := congrArg m hBase
  have hm : IsLocalMax m p := by
    filter_upwards [hV.mem_nhds hpV] with q hq
    have hh := (hMax (e q) hq.2).1
    rwa [hFn q hq,h0m] at hh
  refine ⟨c,A,V,hA,hCA,hV,hpV,inter_subset_left,hm,?_⟩
  intro q hq
  have hh := (hMax (e q) hq.2).2
  rwa [hFn q hq,h0m] at hh

variable [PreconnectedSpace M]

/-- Raw original effective Hamiltonian inputs produce the local
maxima for an actual primitive ambient column basis of the original
full stabilizer. This is deliberately not a global support theorem. -/
theorem exists_actualOriginalUnmarkedPrimitiveMomentLocalMaxima
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ∃ (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W),
      letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
      ∃ (K : Type) (hK : Fintype K),
        letI : Fintype K := hK
        ∃ (a : K → N → ℤ) (b : Basis K ℂ S.W) (e : PartialDiffeomorph Iₘ Iₘ M E ∞),
          p ∈ e.source ∧ e p = 0 ∧ e.symm 0 = p ∧
          (∀ (j : K) (m : ℤ) (z : N → ℤ), m • z = a j → IsUnit m) ∧
          range (actualIntegerArrayMonomial a) = (ψ.stabilizer p : Set G) ∧
          (∀ q ∈ e.source, ∀ t : K → Circle, ψ.action (actualIntegerArrayMonomial a t) q ∈ e.source ∧
            e (ψ.action (actualIntegerArrayMonomial a t) q) =
              (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E) (e q)) ∧
          ∀ k : K,
            let m := fun q : M ↦ μ q (actualUnmarkedPrimitiveAmbientVelocity a k)
            ∃ (c : E →L[ℝ] ℂ) (A : ℂ →L[ℝ] E) (V : Set M),
              (∀ z : ℂ, A z = (z • b k : S.W).val) ∧ (∀ z : ℂ, c (A z) = z) ∧
              IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧ IsLocalMax m p ∧
              ∀ q ∈ V, m q = m p ↔ c (e q) = 0 := by
  obtain ⟨S,P,hB,K,hK,b,_φ,L,χ,-,hInv,hPrim,-,hRng,hb⟩ :=
    exists_actualOriginalUnmarkedPrimitiveToricPhase ψ p Ω μ hμ hω hEff hToric
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  letI : Fintype K := hK
  let a := actualUnmarkedPrimitiveCharacterColumn L
  obtain ⟨e,hp0,he0,hBase,hEq,hMax⟩ :=
    actualOriginalUnmarkedPrimitiveMoment_local_maximum ψ p a χ hInv Ω μ hω hμ S P hB b hb
  exact ⟨S,P,K,hK,a,b,e,hp0,he0,hBase,hPrim,hRng,hEq,hMax⟩

#print axioms actualOriginalUnmarkedPrimitiveMoment_local_maximum
#print axioms exists_actualOriginalUnmarkedPrimitiveMomentLocalMaxima
end CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveLocalMaximum
