import CannasHarness.Chapter30ActualCrossWindowRefinementDomain
import CannasHarness.Chapter30ActualBetaNativeWindowMeasure
import CannasHarness.Chapter30ActualOriginalCrossWindowBetaDensity

/-! Exact transport of the actual beta measure through each open
inclusion and through the signed small diffeomorphism. The
comparison is made in the same original quotient measurable
space, and does not identify distinct original slices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
open Ch30ActualReducedBeta Ch30ActualIsotropyBetaRefinement

section Invariance
variable {K E L : Type*} [Group K] [MulAction K L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
  [MeasurableSpace L] [BorelSpace L]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_beta_coarse_mass_preserved_by_signed_action
    {m : ℕ} (β : SymplecticForm E L) (a : RealCoordinates (2*m)≃L[ℝ]E) (u : L)
    (V : Opens L) (hV : (V:Set L)⊆(chartAt E u).source)
    (hInv : ∀ (k : K) z,k•z∈V ↔ z∈V)
    (hs : ∀ k : K,ContMDiff IE IE ∞ (fun y : L=>k•y))
    (hω : ∀ k : K,Form.pullback (fun y : L=>k•y) β.form=β.form)
    (k : K) (B : Set L) :
    let σ := actualBetaNativeWindowMeasure β a u V
    σ ((fun z : L=>k•z) '' B)=σ B := by
  letI : ContinuousConstSMul K L := ⟨fun k'=>(hs k').continuous⟩
  let σ := actualBetaNativeWindowMeasure β a u V
  let f : L→L := fun z=>k•z
  have hImg : (V:Set L)=f '' (V:Set L) := by
    ext y
    constructor
    · intro hy
      exact ⟨k⁻¹•y,(hInv k⁻¹ y).mpr hy,smul_inv_smul k y⟩
    · rintro ⟨z,hz,rfl⟩
      exact (hInv k z).mpr hz
  have he : MeasurableEmbedding f := (Homeomorph.smul k).toMeasurableEquiv.measurableEmbedding
  have hM : Measure.map f σ=σ :=
    actual_beta_native_window_measure_transport β β a a u u f (hs k) he.injective (hω k) V V hV hV hImg
  change σ (f '' B)=σ B
  calc
    σ (f '' B)=(Measure.map f σ) (f '' B) := congrArg (fun ν : Measure L=>ν (f '' B)) hM.symm
    _=σ B := by rw [he.map_apply,preimage_image_eq _ he.injective]
end Invariance

section Transport
variable {E F L₁ L₂ Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace L₁] [ChartedSpace E L₁] [IsManifold 𝓘(ℝ,E) ∞ L₁]
  [TopologicalSpace L₂] [ChartedSpace F L₂] [IsManifold 𝓘(ℝ,F) ∞ L₂]
  [MeasurableSpace L₁] [BorelSpace L₁] [MeasurableSpace L₂] [BorelSpace L₂]
  [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

theorem actual_cross_window_beta_open_inclusion_transport
    {m : ℕ} (α : SymplecticForm E L₁) (β : SymplecticForm F L₂)
    (a₁ b₁ : RealCoordinates (2*m)≃L[ℝ]E) (a₂ b₂ : RealCoordinates (2*m)≃L[ℝ]F)
    (u : L₁) (v : L₂) (P₁ : Opens L₁) (P₂ : Opens L₂) (x : P₁)
    (f : Diffeomorph IE IF P₁ P₂ ∞)
    (hω : Form.pullback f (actualBetaOpenSymplectic β P₂).form=(actualBetaOpenSymplectic α P₁).form)
    (S₁ : Opens P₁) (S₂ : Opens P₂) (hImage : (S₂:Set P₂)=f '' (S₁:Set P₁))
    (hC₁ : (S₁:Set P₁)⊆(chartAt E x).source) (hC₂ : (S₂:Set P₂)⊆(chartAt F (f x)).source)
    (hU₁ : (actualCrossWindowOpenSubchart P₁ S₁:Set L₁)⊆(chartAt E u).source)
    (hU₂ : (actualCrossWindowOpenSubchart P₂ S₂:Set L₂)⊆(chartAt F v).source)
    (p₁ : L₁→Q) (p₂ : L₂→Q) (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    (hP : ∀ z : P₁,p₂ (f z).val=p₁ z.val) :
    Measure.map p₁ (actualBetaNativeWindowMeasure α a₁ u (actualCrossWindowOpenSubchart P₁ S₁)) =
      Measure.map p₂ (actualBetaNativeWindowMeasure β a₂ v (actualCrossWindowOpenSubchart P₂ S₂)) := by
  let i₁ : P₁→L₁ := Subtype.val
  let i₂ : P₂→L₂ := Subtype.val
  let α' := actualBetaOpenSymplectic α P₁
  let β' := actualBetaOpenSymplectic β P₂
  let σ₁ := actualBetaNativeWindowMeasure α' b₁ x S₁
  let σ₂ := actualBetaNativeWindowMeasure β' b₂ (f x) S₂
  let τ₁ := actualBetaNativeWindowMeasure α a₁ u (actualCrossWindowOpenSubchart P₁ S₁)
  let τ₂ := actualBetaNativeWindowMeasure β a₂ v (actualCrossWindowOpenSubchart P₂ S₂)
  have hI₁ : Measure.map i₁ σ₁=τ₁ := actual_beta_native_window_measure_transport
    α' α b₁ a₁ x u i₁ contMDiff_subtype_val Subtype.coe_injective rfl
      S₁ (actualCrossWindowOpenSubchart P₁ S₁) hC₁ hU₁ rfl
  have hI₂ : Measure.map i₂ σ₂=τ₂ := actual_beta_native_window_measure_transport
    β' β b₂ a₂ (f x) v i₂ contMDiff_subtype_val Subtype.coe_injective rfl
      S₂ (actualCrossWindowOpenSubchart P₂ S₂) hC₂ hU₂ rfl
  have hF : Measure.map f σ₁=σ₂ := actual_beta_native_window_measure_transport
    α' β' b₁ b₂ x (f x) f f.contMDiff f.injective hω S₁ S₂ hC₁ hC₂ hImage
  have hEq : (p₂∘i₂)∘f=p₁∘i₁ := funext hP
  change Measure.map p₁ τ₁=Measure.map p₂ τ₂
  rw [←hI₁,←hI₂,Measure.map_map hp₁.measurable measurable_subtype_coe,
    Measure.map_map hp₂.measurable measurable_subtype_coe,←hEq,
    ←Measure.map_map (hp₂.measurable.comp measurable_subtype_coe) f.continuous.measurable,hF]
end Transport

#print axioms actual_beta_coarse_mass_preserved_by_signed_action
#print axioms actual_cross_window_beta_open_inclusion_transport
end CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
