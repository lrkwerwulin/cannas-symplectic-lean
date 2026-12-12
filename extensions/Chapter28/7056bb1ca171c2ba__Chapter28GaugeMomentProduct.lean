import CannasHarness.Chapter28MomentGaugeLaw

/-! Promote an ACTUAL smooth gauge to its ACTUAL smooth group/base
coordinate change, preserving the original moment, action and open region. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28GaugeMomentProduct
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Chapter28MomentGaugeLaw
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ))
local notation "IM" => 𝓘(ℝ,E)

private theorem forward_smooth {U : Set (D →L[ℝ] ℝ)} (h : (D →L[ℝ] ℝ) → G)
    (hh : ContMDiffOn IB IG ∞ h U) :
    ContMDiffOn IP IP ∞ (fun z : G × (D →L[ℝ] ℝ) ↦ (z.1*h z.2,z.2)) (univ ×ˢ U) := by
  have hH : ContMDiffOn IP IG ∞ (fun z : G × (D →L[ℝ] ℝ) ↦ h z.2) (univ ×ˢ U) :=
    hh.comp contMDiff_snd.contMDiffOn (fun _ hz ↦ hz.2)
  exact (contMDiff_fst.contMDiffOn.mul hH).prodMk contMDiff_snd.contMDiffOn

private theorem inverse_smooth {U : Set (D →L[ℝ] ℝ)} (h : (D →L[ℝ] ℝ) → G)
    (hh : ContMDiffOn IB IG ∞ h U) :
    ContMDiffOn IP IP ∞ (fun z : G × (D →L[ℝ] ℝ) ↦ (z.1*(h z.2)⁻¹,z.2)) (univ ×ˢ U) := by
  have hH : ContMDiffOn IP IG ∞ (fun z : G × (D →L[ℝ] ℝ) ↦ h z.2) (univ ×ˢ U) :=
    hh.comp contMDiff_snd.contMDiffOn (fun _ hz ↦ hz.2)
  exact (contMDiff_fst.contMDiffOn.mul hH.inv).prodMk contMDiff_snd.contMDiffOn

/-- Actual invertible group/base coordinate change and its explicit inverse. -/
def gaugeCoordinates (U : Set (D →L[ℝ] ℝ)) (hU : IsOpen U)
    (h : (D →L[ℝ] ℝ) → G) (hh : ContMDiffOn IB IG ∞ h U) :
    OpenPartialHomeomorph (G × (D →L[ℝ] ℝ)) (G × (D →L[ℝ] ℝ)) where
  toFun z := (z.1*h z.2,z.2)
  invFun z := (z.1*(h z.2)⁻¹,z.2)
  source := univ ×ˢ U
  target := univ ×ˢ U
  map_source' z hz := ⟨mem_univ _,hz.2⟩
  map_target' z hz := ⟨mem_univ _,hz.2⟩
  left_inv' z _ := by
    apply Prod.ext
    · simp [mul_assoc]
    · rfl
  right_inv' z _ := by
    apply Prod.ext
    · simp [mul_assoc]
    · rfl
  open_source := isOpen_univ.prod hU
  open_target := isOpen_univ.prod hU
  continuousOn_toFun := (forward_smooth h hh).continuousOn
  continuousOn_invFun := (inverse_smooth h hh).continuousOn

variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}

/-- ACTUAL new equivariant moment product. Its inverse is the actual old
inverse followed by (g,xi)->(g*h(xi)^-1,xi). -/
def gaugeMomentProduct (C : EquivariantMomentProduct ψ μ p)
    (h : (D →L[ℝ] ℝ) → G) (hh : ContMDiffOn IB IG ∞ h C.U) (h0 : h (μ p) = 1) :
    EquivariantMomentProduct ψ μ p := by
  let t := gaugeCoordinates C.U C.base_open h hh
  let r := t.trans C.product
  have hsrc : r.source = univ ×ˢ C.U := by
    ext z
    constructor
    · intro hz; exact hz.1
    · intro hz
      refine ⟨hz,?_⟩
      rw [C.source_eq]
      exact ⟨mem_univ _,hz.2⟩
  have htgt : r.target = C.product.target := by
    ext x
    constructor
    · intro hx; exact hx.1
    · intro hx
      refine ⟨hx,?_⟩
      change C.product.symm x ∈ univ ×ˢ C.U
      rw [← C.source_eq]
      exact C.product.map_target hx
  have hr (g : G) (ξ : D →L[ℝ] ℝ) : r (g,ξ) = C.product (g*h ξ,ξ) := rfl
  have hf : ContMDiffOn IP IP ∞ t t.source := forward_smooth h hh
  have hi : ContMDiffOn IP IP ∞ t.symm t.target := inverse_smooth h hh
  refine ⟨C.U,C.base_open,C.base_center,r,hsrc,?_,?_,?_,?_,?_,?_⟩
  · rw [hr,h0,mul_one]
    exact C.center
  · intro g ξ hξ
    rw [hr,hr,one_mul]
    calc
      C.product (g*h ξ,ξ) = ψ.action (g*h ξ) (C.product (1,ξ)) := C.equivariant _ _ hξ
      _ = ψ.action g (ψ.action (h ξ) (C.product (1,ξ))) := ψ.mul _ _ _
      _ = ψ.action g (C.product (h ξ,ξ)) := congrArg (ψ.action g) (C.equivariant _ _ hξ).symm
  · intro g ξ hξ
    rw [hr]
    exact C.moment _ _ hξ
  · intro g x hx
    rw [htgt] at hx ⊢
    exact C.saturated g x hx
  · exact C.smooth.comp (hf.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  · exact hi.comp (C.inverse_smooth.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)

/-- The new product's section is literally the actual chosen gauge section. -/
theorem gaugeMomentProduct_section (C : EquivariantMomentProduct ψ μ p)
    (h : (D →L[ℝ] ℝ) → G) (hh : ContMDiffOn IB IG ∞ h C.U) (h0 : h (μ p) = 1) :
    momentSection (gaugeMomentProduct C h hh h0) = gaugeSection C h := by
  funext ξ
  change C.product (1*h ξ,ξ) = C.product (h ξ,ξ)
  rw [one_mul]

/-- Consequently its remaining base form is the actual gauge-section pullback. -/
theorem gaugeMomentProduct_baseTwoForm [FiniteDimensional ℝ E] [IsManifold IM ∞ M]
    (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M)
    (h : (D →L[ℝ] ℝ) → G) (hh : ContMDiffOn IB IG ∞ h C.U) (h0 : h (μ p) = 1) :
    baseTwoForm (gaugeMomentProduct C h hh h0) w = Form.pullback (gaugeSection C h) w.form := by
  unfold baseTwoForm
  rw [gaugeMomentProduct_section]

end CannasHarness.Chapter28GaugeMomentProduct
