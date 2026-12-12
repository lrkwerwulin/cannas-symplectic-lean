import CannasHarness.Chapter30ActualMarkedPhaseJacobian

/-! The marked native phase charts can be chosen wholly in a
true shifted fundamental period box. Every Borel subset then
has exactly the same absolute marked Haar mass in its genuine
phase image. This is not division by any stabilizer. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseHaar
open Ch30ActualPhaseCoarea CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I]
local notation "V" => (I→ℝ)
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "ID" => 𝓘(ℝ,D)
local notation "φ" => (actualStockMarkedPhase (I:=I))
local notation "E" => (actualStockMarkedPhaseJet (I:=I))
local instance : ChartedSpace D G := standardCircleProductChartedSpace I

theorem exists_actual_stock_marked_period_interior (x : D) :
    ∃ t : V,∃ U : Opens D, x∈U ∧ (U:Set D)⊆actualStockMarkedLieBox t := by
  let r := (E).symm x
  let t (i : I) := r i-(1/2:ℝ)
  let C := univ.pi (fun i=>Ioo (t i) (t i+1))
  have hC : IsOpen C := isOpen_set_pi finite_univ (fun _ _=>isOpen_Ioo)
  let U : Opens D := ⟨E '' C,(E).isOpenMap _ hC⟩
  refine ⟨t,U,⟨r,?_,(E).apply_symm_apply x⟩,?_⟩
  · intro i _
    change t i<r i ∧ r i<t i+1
    constructor <;> dsimp [t] <;> linarith
  · exact Set.image_mono (fun _ hy i hi=>Ioo_subset_Ioc_self (hy i hi))

/-- A true phase chart simultaneously has coarea phase
coefficient one and the exact restriction of probability Haar. -/
theorem exists_actual_stock_marked_phase_probability_haar_chart (x : D)
    (N : Set D) (hN : IsOpen N) (hx : x∈N) :
    ∃ P : PartialDiffeomorph ID ID D G ∞,x∈P.source ∧ P.source⊆N ∧
      EqOn (P : D→G) φ P.source ∧
      (∀ z∈P.source,actualCoareaPhaseCoordinateDensity P (actualStockPhaseMulSmooth (I:=I)) z=1) ∧
      ∀ A : Set D,MeasurableSet A → A⊆P.source →
        MeasurableSet (P '' A) ∧
          (haarMeasure (⊤ : PositiveCompacts G)) (P '' A) =
            (actualStockMarkedPhaseBasis (I:=I)).addHaar A := by
  obtain ⟨t,U,hxU,hU⟩ := exists_actual_stock_marked_period_interior x
  obtain ⟨P,hP,hPN,hEq,hD⟩ := exists_actual_stock_marked_phase_unit_density_chart x
    (N∩U) (hN.inter U.isOpen) ⟨hx,hxU⟩
  refine ⟨P,hP,hPN.trans inter_subset_left,hEq,hD,?_⟩
  intro A hA hAP
  let f : P.source→G := fun z=>P z.val
  let A' : Set P.source := Subtype.val ⁻¹' A
  have hf : MeasurableEmbedding f := P.toOpenPartialHomeomorph.isOpenEmbedding_restrict.measurableEmbedding
  have hA' : MeasurableSet A' := measurable_subtype_coe hA
  have he : f '' A'=P '' A := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hAP hy⟩,hy,rfl⟩
  have hM : MeasurableSet (P '' A) := he ▸ hf.measurableSet_image.mpr hA'
  have hImg : P '' A=φ '' A := Set.image_congr (hEq.mono hAP)
  have hSub : A⊆actualStockMarkedLieBox t :=
    hAP.trans (hPN.trans ((inter_subset_right : N∩U⊆U).trans hU))
  refine ⟨hM,?_⟩
  rw [hImg]
  exact actual_stock_marked_phase_probability_haar_Borel_image t A hSub (hImg ▸ hM)

#print axioms exists_actual_stock_marked_period_interior
#print axioms exists_actual_stock_marked_phase_probability_haar_chart
end CannasHarness.Smooth.Ch30ActualPhaseHaar
