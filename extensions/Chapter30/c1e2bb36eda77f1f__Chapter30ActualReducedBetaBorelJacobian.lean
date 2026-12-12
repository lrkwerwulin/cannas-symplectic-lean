import CannasHarness.Chapter30ActualReducedBetaCoordinateJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-! The genuine beta-weighted Euclidean measures of matched
native Borel pieces transform exactly. We transport the measures
along the original restrictions, so nothing is assumed measurable
outside the two actual chart domains. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualReducedBeta

variable {V W M N : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [TopologicalSpace N] [ChartedSpace W N] [IsManifold 𝓘(ℝ,W) ∞ N] {m : ℕ}
local notation "EU" => RealCoordinates (2*m)
local notation "IE" => 𝓘(ℝ,EU)
local notation "IV" => 𝓘(ℝ,V)
local notation "IW" => 𝓘(ℝ,W)

/-- The coefficient comes from the actual normalized top form
and is integrated against the standard Euclidean volume. -/
def actualBetaWeightedCoordinates (α : SymplecticForm V M) (a : EU≃L[ℝ]V) (p : M) : Measure EU :=
  volume.withDensity (fun y=>ENNReal.ofReal (actualBetaChartDensity α a p y))

def actualBetaWeightedPiece (α : SymplecticForm V M) (a : EU≃L[ℝ]V) (p : M) (A : Set EU) :
    Measure A :=
  Measure.comap (Subtype.val : A→EU) (actualBetaWeightedCoordinates α a p)

def actualBetaPieceTransition (t : EU→EU) (A : Set EU) : A→(t '' A) :=
  fun y=>⟨t y.val,⟨y.val,y.property,rfl⟩⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ,V) ∞ M] [IsManifold 𝓘(ℝ,W) ∞ N] in
theorem actual_beta_transition_injOn
    (a : EU≃L[ℝ]V) (b : EU≃L[ℝ]W) (p : M) (q : N) (f : M→N) (hf : Injective f) :
    InjOn (actualBetaTransition a b p q f) (actualBetaOverlap (W:=W) a p q f) := by
  intro y hy z hz h
  apply actual_beta_chart_param_injective a p hy.1 hz.1
  apply hf
  have h₁ := (actual_beta_transition_maps_to_chart a b p q f y hy).2
  have h₂ := (actual_beta_transition_maps_to_chart a b p q f z hz).2
  exact h₁.symm.trans ((congrArg (actualBetaChartParam b q) h).trans h₂)

theorem actual_beta_Borel_piece_weighted_mass
    (α : SymplecticForm V M) (β : SymplecticForm W N) (a : EU≃L[ℝ]V) (b : EU≃L[ℝ]W)
    (p : M) (q : N) (f : M→N) (hf : ContMDiff IV IW ∞ f) (hi : Injective f)
    (hω : Form.pullback f β.form=α.form)
    (A : Set EU) (hA : MeasurableSet A) (hU : A⊆actualBetaOverlap (W:=W) a p q f) :
    let t := actualBetaTransition a b p q f
    MeasurableSet (t '' A) ∧
    actualBetaWeightedCoordinates β b q (t '' A)=actualBetaWeightedCoordinates α a p A := by
  let t := actualBetaTransition a b p q f
  have hD (x : EU) (hx : x∈A) : HasFDerivWithinAt t (fderiv ℝ t x) A x :=
    (actual_beta_transition_smoothAt a b p q f hf x (hU hx)).differentiableAt (by simp)
      |>.hasFDerivAt.hasFDerivWithinAt
  have ht := (actual_beta_transition_injOn a b p q f hi).mono hU
  have hB := measurable_image_of_fderivWithin hA hD ht
  refine ⟨hB,?_⟩
  unfold actualBetaWeightedCoordinates
  rw [withDensity_apply _ hB,withDensity_apply _ hA,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hD ht]
  apply setLIntegral_congr_fun hA
  intro x hx
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ t x).toLinearMap| *
    ENNReal.ofReal (actualBetaChartDensity β b q (t x)) =
      ENNReal.ofReal (actualBetaChartDensity α a p x)
  rw [(actual_beta_signed_and_absolute_chart_jacobian α β a b p q f hf hω x (hU hx)).2.1,
    ENNReal.ofReal_mul (abs_nonneg _)]

theorem actual_beta_weighted_piece_transition_map_eq
    (α : SymplecticForm V M) (β : SymplecticForm W N) (a : EU≃L[ℝ]V) (b : EU≃L[ℝ]W)
    (p : M) (q : N) (f : M→N) (hf : ContMDiff IV IW ∞ f) (hi : Injective f)
    (hω : Form.pullback f β.form=α.form)
    (A : Set EU) (hA : MeasurableSet A) (hU : A⊆actualBetaOverlap (W:=W) a p q f) :
    let t := actualBetaTransition a b p q f
    Measurable (actualBetaPieceTransition t A) ∧
    Measure.map (actualBetaPieceTransition t A) (actualBetaWeightedPiece α a p A) =
      actualBetaWeightedPiece β b q (t '' A) := by
  let t := actualBetaTransition a b p q f
  let F := actualBetaPieceTransition t A
  have hB := (actual_beta_Borel_piece_weighted_mass α β a b p q f hf hi hω A hA hU).1
  have hCt : ContinuousOn t A := fun x hx=>
    (actual_beta_transition_smoothAt a b p q f hf x (hU hx)).continuousAt.continuousWithinAt
  have hMeas : Measurable F := (continuousOn_iff_continuous_restrict.mp hCt).measurable.subtype_mk
  refine ⟨hMeas,?_⟩
  ext B hBM
  rw [Measure.map_apply hMeas hBM]
  let C := (Subtype.val : A→EU) '' (F ⁻¹' B)
  have hC : MeasurableSet C :=
    (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr (hMeas hBM)
  have hCA : C⊆A := by
    rintro y ⟨x,_,hx⟩
    rw [←hx]
    exact x.property
  have hEq : t '' C=(Subtype.val : (t '' A)→EU) '' B := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨F x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hEq⟩ := x.property
      let z : A := ⟨y,hy⟩
      have hF : F z=x := Subtype.ext hEq
      refine ⟨y,⟨z,?_,rfl⟩,hEq⟩
      change F z∈B
      rwa [hF]
  unfold actualBetaWeightedPiece
  rw [(MeasurableEmbedding.subtype_coe hA).comap_apply,
    (MeasurableEmbedding.subtype_coe hB).comap_apply,←hEq]
  exact (actual_beta_Borel_piece_weighted_mass α β a b p q f hf hi hω C hC
    (hCA.trans hU)).2.symm

section Quotient
variable {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]

/-- Equality in the SAME target Borel space for true matched
chart pieces. The input commutation will be obtained from the
literal original orbit representatives, not measure assumptions. -/
theorem actual_beta_weighted_pieces_to_same_quotient
    (α : SymplecticForm V M) (β : SymplecticForm W N) (a : EU≃L[ℝ]V) (b : EU≃L[ℝ]W)
    (p : M) (q : N) (f : M→N) (hf : ContMDiff IV IW ∞ f) (hi : Injective f)
    (hω : Form.pullback f β.form=α.form)
    (π₁ : M→Q) (π₂ : N→Q) (h₂ : Continuous π₂)
    (hπ : π₂∘f=π₁)
    (A : Set EU) (hA : MeasurableSet A) (hU : A⊆actualBetaOverlap (W:=W) a p q f) :
    let t := actualBetaTransition a b p q f
    Measure.map (fun y : A=>π₁ (actualBetaChartParam a p y.val)) (actualBetaWeightedPiece α a p A) =
      Measure.map (fun z : t '' A=>π₂ (actualBetaChartParam b q z.val))
        (actualBetaWeightedPiece β b q (t '' A)) := by
  let t := actualBetaTransition a b p q f
  let g₁ : A→Q := fun y=>π₁ (actualBetaChartParam a p y.val)
  let g₂ : (t '' A)→Q := fun y=>π₂ (actualBetaChartParam b q y.val)
  have hImage : t '' A⊆actualBetaChartDomain b q := by
    rintro _ ⟨x,hx,rfl⟩
    exact (actual_beta_transition_maps_to_chart a b p q f x (hU hx)).1
  have hg₂ : Measurable g₂ := by
    have hC : ContinuousOn (π₂∘actualBetaChartParam b q) (t '' A) := fun y hy=>
      ((h₂.continuousAt.comp ((actual_beta_chart_param_smooth b q y (hImage hy)).continuousAt))).continuousWithinAt
    exact (continuousOn_iff_continuous_restrict.mp hC).measurable
  have hG : g₂∘actualBetaPieceTransition t A=g₁ := by
    funext y
    change π₂ (actualBetaChartParam b q (t y.val))=π₁ (actualBetaChartParam a p y.val)
    rw [(actual_beta_transition_maps_to_chart a b p q f y.val (hU y.property)).2]
    exact congrFun hπ (actualBetaChartParam a p y.val)
  obtain ⟨hMeas,hEq⟩ := actual_beta_weighted_piece_transition_map_eq α β a b p q f hf hi hω A hA hU
  change Measure.map g₁ _=Measure.map g₂ _
  rw [←hEq,Measure.map_map hg₂ hMeas,hG]
end Quotient

#print axioms actualBetaWeightedPiece
#print axioms actual_beta_Borel_piece_weighted_mass
#print axioms actual_beta_weighted_piece_transition_map_eq
#print axioms actual_beta_weighted_pieces_to_same_quotient
end CannasHarness.Smooth.Ch30ActualReducedBeta
