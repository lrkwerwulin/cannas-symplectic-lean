import CannasHarness.Chapter28MomentProductPullback

/-!
# Closedness of the ACTUAL residual base two-form

This is a bounded native calculation for the section of the genuine
moment product, not a rerun/re-proof of the general principal reduction
or manifold naturality provider closure. The existing original form's
chartwise closedness is converted via the actual section chart and
Mathlib's extDeriv_pullback to ordinary closedness on the actual open base.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentBaseClosed
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28MomentProductDifferential
open CannasHarness.Chapter28MomentProductPullback
-- Bounded coefficient-level proof glue adapted from the exact archived
-- Chapter23NativeReducedSmooth private altComp_contDiffAt, not new geometric scope.
private theorem coefficient_precomposition_smoothAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {a : A → E [⋀^Fin 2]→L[ℝ] ℝ} {l : A → F →L[ℝ] E} {x : A}
    (ha : ContDiffAt ℝ ∞ a x) (hl : ContDiffAt ℝ ∞ l x) :
    ContDiffAt ℝ ∞ (fun z ↦ (a z).compContinuousLinearMap (l z)) x := by
  let b := Module.finBasis ℝ F
  let W := Fin 2 → Fin (Module.finrank ℝ F)
  let U := F [⋀^Fin 2]→L[ℝ] ℝ
  let evalMap : U →ₗ[ℝ] (W → ℝ) :=
    {toFun := fun J w ↦ J (fun j ↦ b (w j))
     map_add' := by intro J K; ext w; rfl
     map_smul' := by intro t J; ext w; rfl}
  have hi : Function.Injective evalMap := by
    intro J K h
    have hm := Module.Basis.ext_multilinear (f := J.toAlternatingMap.toMultilinearMap)
      (g := K.toAlternatingMap.toMultilinearMap) (fun _ ↦ b)
      (fun w ↦ congrFun h w)
    ext w
    exact DFunLike.congr_fun hm w
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective evalMap (LinearMap.ker_eq_bot.mpr hi)
  let Lc := L.toContinuousLinearMap
  let T := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin 2 ↦ F) (fun _ ↦ E) ℝ
  let C := fun z ↦ T (fun _ : Fin 2 ↦ l z) ((a z).toContinuousMultilinearMap)
  have hC : ContDiffAt ℝ ∞ C x := by
    apply ContDiffAt.clm_apply
    · have ht : ContDiff ℝ ∞ T := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (ι := Fin 2)
        (E := fun _ ↦ F →L[ℝ] E)
        (F := ((E [×2]→L[ℝ] ℝ) →L[ℝ] (F [×2]→L[ℝ] ℝ))) T
      exact ht.contDiffAt.comp x (contDiffAt_pi.2 (fun _ ↦ hl))
    · exact (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).contDiff.contDiffAt.comp x ha
  have hV : ContDiffAt ℝ ∞ (fun z ↦ evalMap ((a z).compContinuousLinearMap (l z))) x := by
    apply contDiffAt_pi.2
    intro w
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ F) ℝ
      (fun j ↦ b (w j))).contDiff.contDiffAt.comp x hC
  have hh := Lc.contDiff.contDiffAt.comp x hV
  have he : (fun z ↦ Lc (evalMap ((a z).compContinuousLinearMap (l z)))) =
      fun z ↦ (a z).compContinuousLinearMap (l z) := by
    funext z
    exact LinearMap.congr_fun hL _
  change ContDiffAt ℝ ∞ (fun z ↦ Lc (evalMap ((a z).compContinuousLinearMap (l z)))) x at hh
  rwa [he] at hh


variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}
local notation "IB" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "IM" => 𝓘(ℝ,E)

/-- The original section pullback in the fixed ordinary base model. -/
def baseCoefficient (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M)
    (ξ : D →L[ℝ] ℝ) : (D →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ := baseTwoForm C w ξ

private theorem baseCoefficient_local_formula (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) :
    ∃ l : (D →L[ℝ] ℝ) → E, ContDiffAt ℝ ∞ l ξ ∧
      l ξ ∈ (chartAt E (momentSection C ξ)).target ∧
      baseCoefficient C w =ᶠ[𝓝 ξ] fun η ↦
        (Form.inChart w.form (momentSection C ξ) (l η)).compContinuousLinearMap
          (fderiv ℝ l η) := by
  let s := momentSection C
  let c := chartAt E (s ξ)
  let l : (D →L[ℝ] ℝ) → E := c ∘ s
  have hs (η : D →L[ℝ] ℝ) (hη : η ∈ C.U) : ContMDiffAt IB IM ∞ s η :=
    (momentSection_contMDiffOn C η hη).contMDiffAt (C.base_open.mem_nhds hη)
  have hx : s ξ ∈ c.source := mem_chart_source E (s ξ)
  have he : ∀ᶠ η in 𝓝 ξ, s η ∈ c.source :=
    (hs ξ hξ).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)
  have hl (η : D →L[ℝ] ℝ) (hη : η ∈ C.U) (hcη : s η ∈ c.source) :
      ContDiffAt ℝ ∞ l η :=
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (s ξ)) hcη).comp η
      (hs η hη)).contDiffAt
  have H : baseCoefficient C w =ᶠ[𝓝 ξ] fun η ↦
      (Form.inChart w.form (s ξ) (l η)).compContinuousLinearMap (fderiv ℝ l η) := by
    filter_upwards [C.base_open.mem_nhds hξ,he] with η hη hcη
    have hlocal : c.symm ∘ l =ᶠ[𝓝 η] s := by
      filter_upwards [(hs η hη).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcη)] with ζ hζ
      exact c.left_inv hζ
    have hg : MDifferentiableAt IM IM c.symm (l η) :=
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (s ξ))
        (c.map_source hcη) : ContMDiffAt IM IM ∞ c.symm (l η)).mdifferentiableAt (by simp)
    have hd := hlocal.mfderiv_eq (I := IB) (I' := IM)
    rw [mfderiv_comp η hg ((hl η hη hcη).differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv] at hd
    apply ContinuousAlternatingMap.ext
    intro v
    have hpt : c.symm (l η) = s η := c.left_inv hcη
    have hv := congrArg (fun A : (D →L[ℝ] ℝ) →L[ℝ] E ↦ fun i ↦ A (v i)) hd
    exact (congrArg₂ (fun x : M ↦ fun vs : Fin 2 → E ↦ w.form x vs) hpt hv).symm
  exact ⟨l,hl ξ hξ hx,c.map_source hx,H⟩

/-- The original base two-form is closed at EVERY point of its open
base; its vanishing derivative is derived, not an added hypothesis. -/
theorem baseCoefficient_extDeriv_eq_zero (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) :
    extDeriv (baseCoefficient C w) ξ = 0 := by
  obtain ⟨l,hl,ht,H⟩ := baseCoefficient_local_formula C w hξ
  let c := chartAt E (momentSection C ξ)
  have ha := ((w.isSymplectic.1 (momentSection C ξ) (l ξ) ht).contDiffAt
    (c.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hz := w.isSymplectic.2.1 (momentSection C ξ) (l ξ) ht
  unfold extDerivWithin at hz
  rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds ht)] at hz
  have h2 : ContDiffAt ℝ 2 l ξ := hl.of_le (by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  rw [H.extDeriv_eq,extDeriv_pullback ha h2 (by simp)]
  change (extDeriv (Form.inChart w.form (momentSection C ξ)) (l ξ)).compContinuousLinearMap _ = 0
  unfold extDeriv
  rw [hz]
  rfl

/-- Smoothness of the ACTUAL base coefficient field on its actual open
base. Finite coordinate evaluation is only proof glue, not an assumed
smoothness/closedness or alternative two-form. -/
theorem baseCoefficient_contDiffAt [FiniteDimensional ℝ D]
    (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M)
    {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) :
    ContDiffAt ℝ ∞ (baseCoefficient C w) ξ := by
  obtain ⟨l,hl,ht,H⟩ := baseCoefficient_local_formula C w hξ
  let a := Form.inChart w.form (momentSection C ξ) ∘ l
  have ha : ContDiffAt ℝ ∞ a ξ :=
    ((w.isSymplectic.1 (momentSection C ξ) (l ξ) ht).contDiffAt
      ((chartAt E (momentSection C ξ)).open_target.mem_nhds ht)).comp ξ hl
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ l) ξ := hl.fderiv_right (by simp)
  exact (coefficient_precomposition_smoothAt ha hd).congr_of_eventuallyEq H

theorem baseCoefficient_contDiffOn [FiniteDimensional ℝ D]
    (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M) :
    ContDiffOn ℝ ∞ (baseCoefficient C w) C.U :=
  fun _ hξ ↦ (baseCoefficient_contDiffAt C w hξ).contDiffWithinAt

private theorem baseTwoForm_inChart (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) (ζ : D →L[ℝ] ℝ) :
    Form.inChart (baseTwoForm C w) ζ = baseCoefficient C w := by
  funext ξ
  apply ContinuousAlternatingMap.ext
  intro v
  change ((baseTwoForm C w ξ).compContinuousLinearMap
    (mfderiv IB IB (id : (D →L[ℝ] ℝ) → _) ξ)) v = _
  rw [mfderiv_id]
  rfl

/-- Closedness in the exact accepted native exterior-derivative interface,
on the actual open base where the section is smooth. -/
theorem baseTwoForm_exteriorDerivative_eq_zero (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) :
    Form.exteriorDerivative (baseTwoForm C w) ξ = 0 := by
  unfold Form.exteriorDerivative
  rw [baseTwoForm_inChart]
  change (extDerivWithin (baseCoefficient C w) univ ξ).compContinuousLinearMap _ = 0
  rw [extDerivWithin_univ,baseCoefficient_extDeriv_eq_zero C w hξ]
  rfl

/-- Actual smooth local chart coefficients, not a smoothness hypothesis. -/
theorem baseTwoForm_inChart_contDiffOn [FiniteDimensional ℝ D]
    (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M) (ζ : D →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (Form.inChart (baseTwoForm C w) ζ) C.U := by
  rw [baseTwoForm_inChart]
  exact baseCoefficient_contDiffOn C w

end CannasHarness.Chapter28MomentBaseClosed
