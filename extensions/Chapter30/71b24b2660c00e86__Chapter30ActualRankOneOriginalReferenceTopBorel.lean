import CannasHarness.Chapter30ActualRankOneOriginalReferenceTopFrame
import CannasHarness.Chapter30ActualFreeOriginalReducedLiouville
import CannasHarness.Chapter30ActualSymplectomorphismTopVolume

/-! Compare the signed coefficient of the actual reference
top wedge with the normalized original reduced symplectic
volume in a genuine base chart. On an actual product Borel
piece, the positive unit phase interval then integrates the
same coefficient to the original reduced chart mass. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7100000

noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualRankOneRechart Ch30BookCircle Ch30NativeChern Ch30ActualPhaseHaar
open Ch30ActualSliceLevelAtlas Ch30ActualCrossWindow Ch30ActualReferenceTopFrame
open Ch30ActualTopWedge Ch30LiteralLiouville
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] [Unique I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "N" => actualFreeReducedHalfDimension I n
local notation "EF" => RealCoordinates (2*N)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance originalReferenceTopBorelProduct : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hω : ψ.IsSymplectic w) (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)
include hω hFree
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "CData" => BookNativeStockWeightedReferenceCurvature Atlas
local notation "Reduced" => actualFreeOriginalReducedSymplectic hμ c hω hR hFree

/-- Signed real coefficient in the actual positive-time and
chart-horizontal derivative directions at (t,y). -/
def actualRankOneReferenceTopCoefficient :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    CData→(Atlas).cover.Index→Circle→Q→ℝ→EF→ℝ := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro K i g b t y
  let e := (chartAt EF b).symm
  let q := e y
  let φ := bookNativePrincipalPhysicalParam Atlas i g
  let J : (ℝ×EF)→L[ℝ]EL := mfderiv (ModelWithCorners.prod IR IF) IL φ (t,q)
  let v : Fin (2*N)→EF := (show EF→L[ℝ]EF from mfderiv IF IF e y)∘actualLiouvilleOrderedBasis N
  exact bookNativePrincipalHorizontalTopTensor p (bookNativeWeightedPrincipalConnection Atlas K.weights)
    (actualOriginalSmoothSymplecticVolume Reduced) (φ (t,q))
      (Fin.cons (J (1,0)) (fun j=>J (0,v j)))

theorem actual_rank_one_reference_top_coefficient_eq_reduced_signed :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ (K : CData) (i : (Atlas).cover.Index) (g : Circle) (b : Q) (t : ℝ) (y : EF),
      (chartAt EF b).symm y∈(Atlas).cover.opens i→
      actualRankOneReferenceTopCoefficient hμ c hR hω hFree K i g b t y=
        actualSignedLiouvilleInChart Reduced b y := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro K i g b t y hy
  let e := (chartAt EF b).symm
  let q := e y
  let α := bookNativeWeightedPrincipalConnection Atlas K.weights
  let Ω := actualOriginalSmoothSymplecticVolume Reduced
  let g' := actualBookCircleExp t*g
  let φ := bookNativePrincipalPhysicalParam Atlas i g
  let J : (ℝ×EF)→L[ℝ]EL := mfderiv (ModelWithCorners.prod IR IF) IL φ (t,q)
  let v : Fin (2*N)→EF := (show EF→L[ℝ]EF from mfderiv IF IF e y)∘actualLiouvilleOrderedBasis N
  change bookNativePrincipalHorizontalTopTensor p α Ω (φ (t,q))
    (Fin.cons (J (1,0)) (fun j=>J (0,v j)))=_
  have hZ : φ (t,q)=bookNativeTranslatedSection Atlas i g' q := by
    change (Act).action (actualBookCircleExp t) ((Act).action g ((Atlas).sec i q))=
      (Act).action (actualBookCircleExp t*g) ((Atlas).sec i q)
    exact ((Act).mul _ _ _).symm
  have hJ : J=bookNativePrincipalPhysicalJet Atlas i g' q :=
    book_native_principal_physical_jet_at_time Atlas i g t q hy
  rw [hZ,hJ,book_native_principal_horizontal_top_tensor_coefficient Atlas
    (actual_rank_one_original_reference_stock_projection_invariant hμ c hR)
      i g' q hy α K.alpha_period_one Ω v]
  exact (actual_signed_liouville_coordinates_eq_native_top_eval Reduced e y).symm

variable [SecondCountableTopology M]

/-- Actual Borel coordinate integral on the exact one-turn
product over any Borel piece in the common original patches.
The result is the already constructed native reduced measure,
not an asserted new measure on the entire reference total space. -/
theorem actual_rank_one_reference_borel_top_piece_eq_reduced :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (K : CData) (i : (Atlas).cover.Index) (g : Circle) (b : Q) (a : ℝ) (V : Set EF),
      MeasurableSet V→V⊆(chartAt EF b).target→
      ((chartAt EF b).symm '' V)⊆(Atlas).cover.opens i→
      (∫⁻ x in Ioc a (a+1)×ˢ V,ENNReal.ofReal |actualRankOneReferenceTopCoefficient hμ c hR hω hFree
        K i g b x.1 x.2| ∂((volume:Measure ℝ).prod (volume:Measure EF)))=
          (actualFreeOriginalReducedLiouville hμ c hω hR hFree).measure ((chartAt EF b).symm '' V) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  intro K i g b a V hV hTarget hPatch
  let θ := (volume:Measure ℝ).restrict (Ioc a (a+1))
  let ν := (volume:Measure EF).restrict V
  let ρ : EF→ℝ≥0∞ := fun y=>ENNReal.ofReal (liouvilleDensity Reduced b y)
  have hρ : AEMeasurable ρ ν :=
    ((ENNReal.continuous_ofReal.comp_continuousOn
      (actual_original_liouvilleDensity_continuousOn Reduced b)).mono hTarget).aemeasurable hV
  have hmeas : MeasurableSet (Ioc a (a+1)×ˢ V) := measurableSet_Ioc.prod hV
  have hLen : a+1-a=1 := by ring
  have hθ : θ univ=1 := by
    rw [show θ univ=volume (Ioc a (a+1)) from Measure.restrict_apply_univ _,
      Real.volume_Ioc,hLen,ENNReal.ofReal_one]
  have hmap : Measure.map (Prod.snd : ℝ×EF→EF) (θ.prod ν)=ν := by
    rw [Measure.map_snd_prod,hθ,one_smul]
  have hρmap : AEMeasurable ρ (Measure.map (Prod.snd : ℝ×EF→EF) (θ.prod ν)) := hmap.symm ▸ hρ
  calc
    _ = ∫⁻ x in Ioc a (a+1)×ˢ V,ρ x.2 ∂((volume:Measure ℝ).prod (volume:Measure EF)) := by
      apply setLIntegral_congr_fun hmeas
      intro x hx
      change ENNReal.ofReal |actualRankOneReferenceTopCoefficient hμ c hR hω hFree K i g b x.1 x.2|=ρ x.2
      rw [actual_rank_one_reference_top_coefficient_eq_reduced_signed hμ c hR hω hFree K i g b x.1 x.2
        (hPatch ⟨x.2,hx.2,rfl⟩),actual_signed_liouville_chart_abs Reduced b x.2 (hTarget hx.2)]
    _ = ∫⁻ x,ρ x.2 ∂(θ.prod ν) := by rw [Measure.prod_restrict]
    _ = ∫⁻ y,ρ y ∂(Measure.map (Prod.snd : ℝ×EF→EF) (θ.prod ν)) :=
      (lintegral_map' hρmap measurable_snd.aemeasurable).symm
    _ = _ := by
      rw [hmap]
      exact ((actualFreeOriginalReducedLiouville hμ c hω hR hFree).local_density b V hV hTarget).symm

#print axioms actualRankOneReferenceTopCoefficient
#print axioms actual_rank_one_reference_top_coefficient_eq_reduced_signed
#print axioms actual_rank_one_reference_borel_top_piece_eq_reduced
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
