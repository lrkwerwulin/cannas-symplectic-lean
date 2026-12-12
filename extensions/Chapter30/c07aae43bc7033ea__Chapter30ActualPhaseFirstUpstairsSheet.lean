import CannasHarness.Chapter30ActualSaturatedPhaseCoverDivisor

/-! The actual product parameter has an injective native phase
and slice branch on its true domain. Push a Borel coordinate
piece into the covering source using that same map. The
phase-first clock integral computes the same upstairs
Liouville measure on this one sheet, without a degree factor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas

section Open
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem actual_coarea_partial_homeomorph_borel_image
    (e : OpenPartialHomeomorph E F) (U : Set E) (hU : MeasurableSet U) (hD : U⊆e.source) :
    MeasurableSet (e '' U) := by
  let f : e.source→F := fun x=>e x.val
  have hf : MeasurableEmbedding f := e.isOpenEmbedding_restrict.measurableEmbedding
  have he : f '' ((Subtype.val : e.source→E) ⁻¹' U)=e '' U := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.val,ha,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,hD ht⟩,ht,rfl⟩
  exact he ▸ hf.measurableSet_image.mpr (measurable_subtype_coe hU)

theorem actual_coarea_partial_homeomorph_restricted_borel_preimage
    (e : OpenPartialHomeomorph E F) (T : Set F) (hT : MeasurableSet T) :
    MeasurableSet (e.source ∩ e ⁻¹' T) := by
  let f : e.source→F := fun x=>e x.val
  have hf : MeasurableEmbedding f := e.isOpenEmbedding_restrict.measurableEmbedding
  have hVal : MeasurableEmbedding (Subtype.val : e.source→E) :=
    MeasurableEmbedding.subtype_coe e.open_source.measurableSet
  have he : (Subtype.val : e.source→E) '' (f ⁻¹' T) = e.source ∩ e ⁻¹' T := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  exact he ▸ hVal.measurableSet_image.mpr (hf.measurable hT)
end Open

variable {G D B X : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD

variable (P : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) D G ∞)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)

def actualCoareaSourceParam : OpenPartialHomeomorph (D×(TD×KS)) (G×X) :=
  P.toOpenPartialHomeomorph.prod a.symm.toOpenPartialHomeomorph

theorem actual_coarea_source_param_domain :
    (actualCoareaSourceParam P a).source = actualCoareaProductDomain P a := rfl

section Line
variable [CommGroup G]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]
  {M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (G×X)] [BorelSpace (G×X)]

/-- The actual upstairs sheet's original-moment pushforward equals
the locally constructed phase-first density. The sheet equality
can be instantiated with the very same actual signed Liouville
measure produced by the finite covering theorem. -/
theorem actual_upstairs_sheet_moment_eq_phase_first
    (η : LiouvilleMeasure w) (τ : Measure (G×X))
    (hSheet : ∀ S : Set (G×X), MeasurableSet S → InjOn W.ambient S →
      τ S=η.measure (W.ambient '' S))
    (hω : ψ.IsSymplectic w) (k : Fin (2*n) ≃ ActualCoareaSlot I J)
    (p : M) (O : Set (D×(TD×KS))) (hO : IsOpen O)
    (hDom : O⊆actualCoareaProductDomain P a) (hInj : InjOn (actualCoareaProductParam W P a) O)
    (hStock : O⊆(actualCoareaProductParam W P a) ⁻¹' (chartAt ES p).source)
    (U : Set (D×(TD×KS))) (hU : MeasurableSet U) (hUO : U⊆O) :
    Measure.map (μ∘W.ambient) (τ.restrict (actualCoareaSourceParam P a '' U)) =
      ((actualCoareaContinuousDualBasis b).addHaar).withDensity
        (actualCoareaOriginalPhaseFirstDensity W P a μ hμ hmul hFirst b d U) := by
  let l := actualCoareaSourceParam P a
  let f := actualCoareaProductParam W P a
  let F := W.ambient
  let S := l '' U
  have hS : MeasurableSet S := actual_coarea_partial_homeomorph_borel_image l U hU (hUO.trans hDom)
  have hFI : InjOn F S := by
    rintro _ ⟨v,hv,rfl⟩ _ ⟨v',hv',rfl⟩ he
    exact congrArg l (hInj (hUO hv) (hUO hv') (show f v=f v' from he))
  have hSImage : F '' S=f '' U := Set.image_image F l U
  have hFm : Measurable F := W.ambient_localDiff.contMDiff.continuous.measurable
  have hμm : Measurable μ := hμ.smooth.continuous.measurable
  have hUp : Measure.map (μ∘F) (τ.restrict S) =
      Measure.map μ (η.measure.restrict (f '' U)) := by
    ext V hV
    have hA : MeasurableSet ((μ∘F) ⁻¹' V) := (hμm.comp hFm) hV
    rw [Measure.map_apply (hμm.comp hFm) hV,Measure.restrict_apply hA,
      hSheet _ (hA.inter hS) (hFI.mono inter_subset_right),
      Measure.map_apply hμm hV,Measure.restrict_apply (hμm hV)]
    apply congrArg η.measure
    rw [←hSImage]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy.1,⟨y,hy.2,rfl⟩⟩
    · rintro ⟨hx,y,hy,rfl⟩
      exact ⟨y,⟨hx,hy⟩,rfl⟩
  exact hUp.trans (actual_original_moment_pushforward_eq_phase_first_on_piece W P a μ hμ hmul
    hFirst b d η hω k p O hO hDom hInj hStock U hU hUO)
end Line

#print axioms actual_coarea_partial_homeomorph_borel_image
#print axioms actual_coarea_partial_homeomorph_restricted_borel_preimage
#print axioms actual_upstairs_sheet_moment_eq_phase_first
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
