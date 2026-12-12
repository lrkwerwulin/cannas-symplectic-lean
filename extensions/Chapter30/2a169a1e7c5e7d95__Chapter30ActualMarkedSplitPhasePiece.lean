import CannasHarness.Chapter30ActualPhaseProductWeightedSections
import CannasHarness.Chapter30ActualSaturatedSplitFootprint
import CannasHarness.Chapter30ActualMarkedPhaseHaarLocalChart

/-! Construct genuine phase charts and original injectivity
pieces over one fixed original split, with normalized Haar on
the actual phase group. On arbitrary Borel subpieces of such
a joint chart the actual signed covering measure is exactly
the corresponding phase-Haar times slice weighted mass. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory MeasureTheory.Measure Module
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet

section Phase
variable {I : Type} [Fintype I]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I

theorem actual_coarea_marked_stock_phase_surjective :
    Surjective (actualStockMarkedPhase (I:=I)) := by
  intro g
  choose u hu using fun i=>actual_period_one_circle_exists_unit_rep (g i)
  let L := actualStockMarkedPhaseJet (I:=I)
  refine ⟨L u,?_⟩
  funext i
  change actualStockPeriodExp (L.symm (L u)) i=g i
  rw [L.symm_apply_apply]
  exact (hu i).2

def actualCoareaNativePhaseOver (Y : Type*) [TopologicalSpace Y]
    (P : PartialDiffeomorph 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,CircleProductModel I)
      (CircleProductModel I) (I→Circle) ∞) :
    OpenPartialHomeomorph (D×Y) (G×Y) :=
  P.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl Y)

theorem actual_coarea_native_phase_over_apply {Y : Type*} [TopologicalSpace Y]
    (P : PartialDiffeomorph 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,CircleProductModel I)
      (CircleProductModel I) (I→Circle) ∞) (u : D×Y) :
    actualCoareaNativePhaseOver Y P u=(P u.1,u.2) := rfl
end Phase

variable {I : Type} [Fintype I] {B X M : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "Z" => (TD×KS)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local instance : IsManifold ID ∞ G := standardCircleProductIsManifold I
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
local notation "Hᵖ" => (haarMeasure (⊤ : PositiveCompacts (I→Circle)))

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  (W : ActualNativeMomentWindow ψ B X)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(CircleProductModel I→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (CircleProductModel I→L[ℝ]ℝ)) X
      ((CircleProductModel I→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (CircleProductModel I→L[ℝ]ℝ)) ∞)

structure ActualMarkedFixedSplitPhasePiece (J : Type*) where
  phase : PartialDiffeomorph ID ID D G ∞
  phase_unit : ∀ θ∈phase.source,actualCoareaPhaseCoordinateDensity phase hᵐ θ=1
  phase_Haar : ∀ A : Set D,MeasurableSet A → A⊆phase.source →
    Hᵖ (phase '' A)=(bᵖ).addHaar A
  domain : Opens (D×Z)
  nested : (domain:Set (D×Z))⊆actualCoareaProductDomain phase a
  original_inj : InjOn (actualCoareaProductParam W phase a) domain
  stockCenter : M
  stock_nested : (domain:Set (D×Z))⊆(actualCoareaProductParam W phase a) ⁻¹'
    (chartAt ES stockCenter).source
  order : Fin (2*n)≃ActualCoareaSlot I J

namespace ActualMarkedFixedSplitPhasePiece
variable {W a} {J : Type*} (Q : ActualMarkedFixedSplitPhasePiece W a J)

def coordOpen : Opens (G×Z) :=
  ⟨actualCoareaNativePhaseOver Z Q.phase '' (Q.domain:Set (D×Z)),
    (actualCoareaNativePhaseOver Z Q.phase).isOpen_image_of_subset_source Q.domain.isOpen
      (fun _ hu=>⟨(Q.nested hu).1,mem_univ _⟩)⟩

theorem coordOpen_subset : (Q.coordOpen : Set (G×Z))⊆univ ×ˢ a.target := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨mem_univ _,(Q.nested hv).2⟩

def paramSubset (T : Set (G×Z)) : Set (D×Z) :=
  (Q.domain:Set (D×Z)) ∩ (actualCoareaNativePhaseOver Z Q.phase) ⁻¹' T

theorem paramSubset_image_eq (T : Set (G×Z)) (h : T⊆Q.coordOpen) :
    actualCoareaNativePhaseOver Z Q.phase '' Q.paramSubset T=T := by
  ext g
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv.2
  · intro hg
    obtain ⟨v,hv,rfl⟩ := h hg
    exact ⟨v,⟨hv,hg⟩,rfl⟩

variable [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

theorem paramSubset_borel (T : Set (G×Z)) (hT : MeasurableSet T) :
    MeasurableSet (Q.paramSubset T) := by
  letI : ProperSpace D := FiniteDimensional.proper ℝ D
  letI : ProperSpace TD := FiniteDimensional.proper ℝ TD
  let e := actualCoareaNativePhaseOver Z Q.phase
  have hE := actual_coarea_partial_homeomorph_restricted_borel_preimage e T hT
  have hd : (Q.domain:Set (D×Z))⊆e.source := fun _ h=>⟨(Q.nested h).1,mem_univ _⟩
  have he : (Q.domain:Set (D×Z)) ∩ (e.source∩e ⁻¹' T)=Q.paramSubset T := by
    rw [←inter_assoc,inter_eq_left.mpr hd]
    rfl
  exact he ▸ (Q.domain.isOpen.measurableSet.inter hE)
end ActualMarkedFixedSplitPhasePiece

variable [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
  {J : Type*} [Fintype J] [DecidableEq J]

omit [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [DecidableEq J] in
theorem exists_actual_marked_fixed_split_phase_piece (d : Basis J ℝ KS)
    (v : G×Z) (hv : v.2∈a.target) :
    ∃ Q : ActualMarkedFixedSplitPhasePiece W a J,v∈Q.coordOpen := by
  classical
  obtain ⟨θ,hθ⟩ := actual_coarea_marked_stock_phase_surjective v.1
  obtain ⟨P,hP,_,hSame,hUnit,hMass⟩ :=
    exists_actual_stock_marked_phase_probability_haar_chart θ univ isOpen_univ (mem_univ θ)
  let z : D×Z := (θ,v.2)
  have hz : z∈actualCoareaProductDomain P a := ⟨hP,hv⟩
  obtain ⟨O,hO,hDom,hInj,hStock⟩ := exists_actual_coarea_injective_parameter_piece W P a z hz
  obtain ⟨k⟩ := exists_actual_coarea_euclidean_frame_order W P a bᵖ d z hz
  let Q : ActualMarkedFixedSplitPhasePiece W a J :=
    ⟨P,hUnit,fun A hA hS=>(hMass A hA hS).2,O,hDom,hInj,actualCoareaProductParam W P a z,hStock,k⟩
  exact ⟨Q,z,hO,Prod.ext ((hSame hP).trans hθ) rfl⟩

variable [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

include hμ hFirst in
theorem actual_coarea_marked_split_reduced_density_borel (d : Basis J ℝ KS) (hω : ψ.IsSymplectic w) :
    Measurable (actualCoareaReducedCoordinateDensity W a μ hμ hᵐ hFirst d) := by
  classical
  letI : ProperSpace TD := FiniteDimensional.proper ℝ TD
  let ρ := actualCoareaReducedCoordinateDensity W a μ hμ hᵐ hFirst d
  obtain ⟨P,hP,_,_,hUnit,_⟩ :=
    exists_actual_stock_marked_phase_probability_haar_chart (0:D) univ isOpen_univ (mem_univ _)
  have hOn : ContinuousOn ρ a.target := by
    intro y hy
    let z : D×Z := (0,y)
    have hz : z∈actualCoareaProductDomain P a := ⟨hP,hy⟩
    obtain ⟨U,hUz,hDom,_,hStock⟩ := exists_actual_coarea_injective_parameter_piece W P a z hz
    obtain ⟨k⟩ := exists_actual_coarea_euclidean_frame_order W P a bᵖ d z hz
    have h := actual_coarea_joint_density_continuousOn W P a μ hμ hᵐ hFirst bᵖ d hω k
      (actualCoareaProductParam W P a z) U U.isOpen hDom hStock
    have hC := (h.continuousAt (U.isOpen.mem_nhds hUz))
    exact ContinuousAt.continuousWithinAt (show ContinuousAt ρ y from by
      have he : (actualCoareaJointDensity W P a μ hμ hᵐ hFirst d ∘
          (fun v : Z=>((0:D),v)))=ρ := by
        funext v
        change actualCoareaPhaseCoordinateDensity P hᵐ 0 * ρ v=ρ v
        rw [hUnit _ hP,one_mul]
      rw [←he]
      exact hC.comp (continuous_const.prodMk continuous_id).continuousAt)
  have hm : Measurable (a.target.indicator ρ) :=
    hOn.measurable_piecewise continuousOn_const a.open_target.measurableSet
  have he : a.target.indicator ρ=ρ := by
    funext z
    by_cases hz : z∈a.target
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      change 0 = actualCoareaReducedCoordinateDensity W a μ hμ hᵐ hFirst d z
      rw [actualCoareaReducedCoordinateDensity,dif_neg hz]
  change Measurable ρ
  rw [←he]
  exact hm

variable [DecidableEq I] [MeasurableSpace M]
  [MeasurableSpace ((I→Circle)×X)] [BorelSpace ((I→Circle)×X)]

include hμ hFirst in
theorem actual_marked_fixed_split_phase_piece_mass (d : Basis J ℝ KS)
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (τ : Measure (G×X))
    (hSheet : ∀ S : Set (G×X),MeasurableSet S → InjOn W.ambient S →
      τ S=η.measure (W.ambient '' S))
    (Q : ActualMarkedFixedSplitPhasePiece W a J) (T : Set (G×Z))
    (hT : MeasurableSet T) (hSub : T⊆Q.coordOpen) :
    τ (actualCoareaGroupSliceParam a '' T) =
      ∫⁻ v in T,actualCoareaReducedCoordinateDensity W a μ hμ hᵐ hFirst d v.2
        ∂(Hᵖ.prod (((actualCoareaContinuousDualBasis bᵖ).addHaar).prod d.addHaar)) := by
  letI : ProperSpace TD := FiniteDimensional.proper ℝ TD
  let P := Q.phase
  let L := actualCoareaSourceParam P a
  let F : OpenPartialHomeomorph (G×Z) (G×X) := actualCoareaGroupSliceParam a
  let E := actualCoareaNativePhaseOver Z P
  let A := Q.paramSubset T
  let ρ := actualCoareaReducedCoordinateDensity W a μ hμ hᵐ hFirst d
  let q := ((actualCoareaContinuousDualBasis bᵖ).addHaar).prod d.addHaar
  have hA : MeasurableSet A := Q.paramSubset_borel T hT
  have hA₀ : A⊆Q.domain := inter_subset_left
  have hDom : A⊆actualCoareaProductDomain P a := hA₀.trans Q.nested
  have hEq : E '' A=T := Q.paramSubset_image_eq T hSub
  have hShape : F '' T=L '' A := by
    rw [←hEq,Set.image_image]
    rfl
  have hLS : MeasurableSet (L '' A) := actual_coarea_partial_homeomorph_borel_image L A hA hDom
  have hInj : InjOn W.ambient (L '' A) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg L (Q.original_inj (hA₀ hx) (hA₀ hy) h)
  have hCOV := actual_original_Liouville_measure_coarea_on_native_Borel_piece W P a μ hμ hᵐ hFirst
    bᵖ d η hω Q.order Q.stockCenter A hA hDom (Q.original_inj.mono hA₀)
    (hA₀.trans Q.stock_nested)
  rw [hShape,hSheet _ hLS hInj,Set.image_image]
  change η.measure (actualCoareaProductParam W P a '' A) = _
  rw [hCOV]
  have hW : (∫⁻ v in A,actualCoareaPhaseCoordinateDensity P hᵐ v.1 * ρ v.2
      ∂((bᵖ).addHaar.prod q)) = ∫⁻ v in A,ρ v.2 ∂((bᵖ).addHaar.prod q) := by
    apply setLIntegral_congr_fun hA
    intro v hv
    change actualCoareaPhaseCoordinateDensity Q.phase hᵐ v.1 * ρ v.2=ρ v.2
    rw [Q.phase_unit v.1 (hDom hv).1,one_mul]
  rw [hW]
  have hR := actual_coarea_marked_split_reduced_density_borel W a μ hμ hFirst d hω
  have hE : MeasurableSet (E '' A) := hEq.symm ▸ hT
  have hPhase : A⊆P.source×ˢ (univ:Set Z) := fun _ hv=>⟨(hDom hv).1,mem_univ _⟩
  have hh := actual_phase_product_weighted_phase_image (bᵖ).addHaar Hᵖ q (P : D→G) P.source
    Q.phase_Haar ρ hR (actual_coarea_reduced_coordinate_density_ne_top W a μ hμ hᵐ hFirst d)
    A hA hPhase hE
  change (∫⁻ v in E '' A,ρ v.2 ∂Hᵖ.prod q) =
    ∫⁻ v in A,ρ v.2 ∂((bᵖ).addHaar.prod q) at hh
  rw [hEq] at hh
  exact hh.symm

#print axioms actual_coarea_marked_stock_phase_surjective
#print axioms ActualMarkedFixedSplitPhasePiece.paramSubset_borel
#print axioms exists_actual_marked_fixed_split_phase_piece
#print axioms actual_coarea_marked_split_reduced_density_borel
#print axioms actual_marked_fixed_split_phase_piece_mass
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
