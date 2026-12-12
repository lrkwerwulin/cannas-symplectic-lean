import CannasHarness.Chapter30ActualCircleMoserNullTrace

/-! The true native endpoint comparison maps on the actual narrower
product pull back the original two-form to the literal model.
This assembles genuine time-one transport, not just a prescribed
form derivative or a statement-level endpoint. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 43000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {δ ε c : ℝ} {G F Z : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [IsManifold 𝓘(ℝ,F) ∞ Z] [FiniteDimensional ℝ F] [T2Space Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "D" => (F×ℝ)×ℝ
local notation "IP" => 𝓘(ℝ,D)
local notation "IU" => ModelWithCorners.prod IP IR
local notation "N" => Z×nativeMomentInterval δ
local notation "S" => Z×nativeMomentInterval c
local notation "L" => N×ℝ
local notation "W" => S×ℝ

local instance (priority := 10) actualEndpointBase (d : ℝ) : ChartedSpace (F×ℝ) (Z×nativeMomentInterval d) :=
  prodChartedSpace F Z ℝ (nativeMomentInterval d)
local instance (priority := 10) actualEndpointSpacetime (d : ℝ) : ChartedSpace D ((Z×nativeMomentInterval d)×ℝ) :=
  prodChartedSpace (F×ℝ) (Z×nativeMomentInterval d) ℝ ℝ
local instance actualEndpointBaseMani (d : ℝ) : IsManifold IH ∞ (Z×nativeMomentInterval d) := by
  have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,F) IR) ∞ (Z×nativeMomentInterval d) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h
local instance actualEndpointSpacetimeMani (d : ℝ) :
    IsManifold IP ∞ ((Z×nativeMomentInterval d)×ℝ) := by
  have h : IsManifold IK ∞ ((Z×nativeMomentInterval d)×ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

omit [T2Space Z] in
theorem actual_native_circle_moser_narrow_spacetime_slice
    (hc : c≤δ) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1) (hP : P.IsSmooth)
    (hExact : Form.exteriorDerivative P=Γ-σ) (s : ℝ) :
    let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
    let j := actualNativeCircleMomentProductIncl (Z:=Z) hc
    let Ξ : Form D W 2 := Form.pullback J (actualNativeMoserSpacetimeForm σ P)
    (Form.pullback (fun p : S => (p,s)) Ξ : Form (F×ℝ) S 2)=
      Form.pullback j (actualNativeCouplingAffine Γ σ (1-s)) := by
  dsimp only
  let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
  let j := actualNativeCircleMomentProductIncl (Z:=Z) hc
  let a : S→W := fun p => (p,s)
  let b : N→L := fun p => (p,s)
  let Ξ := actualNativeMoserSpacetimeForm σ P
  have ha : ContMDiff IH IP ∞ a := by
    have he : IP=IK := modelWithCornersSelf_prod
    rw [he]
    exact contMDiff_id.prodMk contMDiff_const
  have hb : ContMDiff IH IP ∞ b := by
    have he : IP=IK := modelWithCornersSelf_prod
    rw [he]
    exact contMDiff_id.prodMk contMDiff_const
  have hJ : ContMDiff IP IP ∞ J := actual_native_circle_moser_narrow_space_incl_smooth hc
  have hj : ContMDiff IH IH ∞ j := actual_native_circle_moment_product_incl_smooth hc
  have he : J ∘ a=b ∘ j := rfl
  change Form.pullback a (Form.pullback J Ξ : Form D W 2)=_
  rw [←actual_native_form_pullback_comp a J ha hJ Ξ,he,
    actual_native_form_pullback_comp j b hj hb Ξ,actual_native_moser_spacetime_slice Γ σ P hP hExact]

/-- The real time-one endpoint on the whole true narrower product
pulls the genuine original (restricted) two-form back to the
genuine model (restricted) two-form. -/
theorem actual_circle_moser_endpoint_pullback_comparison
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (hcε : c≤ε/4) (hΦ : ContMDiff IU IP ∞ Φ.eval) :
    let e := actualNativeCircleMoserEndpointDiffeomorph φ Γ σ P t₀ h Φ hc hcε hΦ
    let j := actualNativeCircleMomentProductIncl (Z:=Z) hc
    (Form.pullback e (Form.pullback j Γ : Form (F×ℝ) S 2) : Form (F×ℝ) S 2)=
      Form.pullback j σ := by
  dsimp only
  let e := actualNativeCircleMoserEndpointDiffeomorph φ Γ σ P t₀ h Φ hc hcε hΦ
  let j := actualNativeCircleMomentProductIncl (Z:=Z) hc
  let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
  let H := actualNativeCircleMoserFlatNarrowTrace φ Γ σ P t₀ h Φ hc
  let Ξ : Form D W 2 := Form.pullback J (actualNativeMoserSpacetimeForm σ P)
  let Q := actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc
  let a (s : ℝ) : S→W := fun p => (p,s)
  let A (s : ℝ) : W→W := fun q => H (q,s)
  have hA (s : ℝ) : ContMDiff IP IP ∞ (A s) :=
    (actual_native_circle_moser_flat_narrow_trace_smooth φ Γ σ P t₀ h Φ hc hΦ).comp
      (contMDiff_id.prodMk contMDiff_const)
  have ha (s : ℝ) : ContMDiff IH IP ∞ (a s) := by
    have he : IP=IK := modelWithCornersSelf_prod
    rw [he]
    exact contMDiff_id.prodMk contMDiff_const
  have hZ (q : W) : Q (q,0)=q := actual_native_circle_moser_narrow_eval_zero φ Γ σ P t₀ h Φ hc q
  have h₀ : A 0 ∘ a 0=a 0 := by
    funext p
    change Q ((p,0),Real.smoothTransition 0)=(p,0)
    rw [Real.smoothTransition.zero,hZ]
  have h₁ : A 1 ∘ a 0=a 1 ∘ e := by
    funext p
    change Q ((p,0),Real.smoothTransition 1)=(e p,1)
    rw [Real.smoothTransition.one]
    refine Prod.ext ?_ ?_
    · rfl
    · simpa using actual_native_circle_moser_narrow_clock φ Γ σ P t₀ h Φ hc hcε
        (p,0) (by norm_num) 1 (by norm_num)
  have hE := actual_native_circle_moser_flat_trace_endpoints φ Γ σ P t₀ h Φ hc hcε hΦ
  have hRpre := congrArg (fun B : Form D W 2 => (Form.pullback (a 0) B : Form (F×ℝ) S 2)) hE
  change Form.pullback (a 0) (Form.pullback (A 1) Ξ : Form D W 2)=
    Form.pullback (a 0) (Form.pullback (A 0) Ξ : Form D W 2) at hRpre
  rw [←actual_native_form_pullback_comp (a 0) (A 1) (ha 0) (hA 1) Ξ,
      ←actual_native_form_pullback_comp (a 0) (A 0) (ha 0) (hA 0) Ξ,h₁,h₀,
      actual_native_form_pullback_comp e (a 1) e.contMDiff (ha 1) Ξ] at hRpre
  have hTime (s : ℝ) : (Form.pullback (a s) Ξ : Form (F×ℝ) S 2)=
      Form.pullback j (actualNativeCouplingAffine Γ σ (1-s)) :=
    actual_native_circle_moser_narrow_spacetime_slice hc Γ σ P h.primitive_smooth h.exact_native s
  rw [hTime 1,hTime 0] at hRpre
  simpa [actualNativeCouplingAffine] using hRpre

#print axioms actual_native_circle_moser_narrow_spacetime_slice
#print axioms actual_circle_moser_endpoint_pullback_comparison
end CannasHarness.Smooth.Ch30ActualCircleCoupling
